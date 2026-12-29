//! Turns the flat instructions that wasm-tools prints into calls on the machine in rust/model/machine.rs, one for each.
//! Any instruction it doesn't know ends it, so nothing is left out in silence.
use std::collections::HashMap;

const KNOWN: [&str; 13] = [
    "ge_u", "gt_u", "lt_u", "eq", "ne", "and", "or", "shl", "add", "sub", "eqz", "load8_u", "load",
];

/// The names in all of a line's `(param $name i32)`, or `local` in place of `param`.
fn names(line: &str, kind: &str) -> Vec<String> {
    let opening = format!("({kind} $");
    line.split(&opening).skip(1).map(|rest| rest.split_once(" i32)").expect("only i32 is known").0.to_string()).collect()
}

fn listed(prefix: &str, count: usize) -> String {
    (0..count).map(|i| format!("{prefix}{i}")).collect::<Vec<_>>().join(", ")
}

/// The line without the comments that wasm-tools adds.
fn plain(line: &str) -> String {
    let line = line.split(";;").next().unwrap_or("");
    let kept: String = line.split("(;").enumerate().map(|(i, part)| if i == 0 { part } else { part.split_once(";)").expect("a comment ends").1 }).collect();
    kept.trim().to_string()
}

fn main() {
    let text = std::io::read_to_string(std::io::stdin()).expect("the program can be read");
    let mut functions: HashMap<String, (usize, usize)> = HashMap::new();
    let mut locals: Vec<String> = Vec::new();
    let mut results = 0;
    // For each block that is open, the name of the loop, or nothing for an if.
    let mut blocks: Vec<Option<String>> = Vec::new();
    let mut last = String::new();
    let mut exported: Vec<String> = Vec::new();
    for line in text.lines().map(plain).filter(|line| !line.is_empty()) {
        let mut words = line.split_whitespace();
        let word = words.next().unwrap_or("").to_string();
        let operand = words.next();
        let name = operand.unwrap_or("").trim_start_matches('$').to_string();
        let mut out: Vec<String> = Vec::new();
        let mut depth = blocks.len();
        let leave = |results: usize| {
            let mut lines: Vec<String> = (0..results).rev().map(|i| format!("let r{i} = m.pop();")).collect();
            lines.push(if results == 1 { "return r0;".to_string() } else { format!("return ({});", listed("r", results)) });
            lines
        };
        if line.starts_with("(func $") {
            locals = names(&line, "param");
            // Newer names are `(param $pos i32)`, one for each.
            let given = line.split("(result ").nth(1).expect("a function has a result").split(')').next().unwrap_or("");
            results = given.split(' ').count();
            functions.insert(name.clone(), (locals.len(), results));
            let kind = if results == 1 { "u32".to_string() } else { format!("({})", vec!["u32"; results].join(", ")) };
            let parameters = locals.iter().map(|local| format!("{local}: u32")).collect::<Vec<_>>().join(", ");
            // A function is only `pub` when the module exports it under its own name.
            let reach = if exported.contains(&name) { "pub " } else { "" };
            println!("{reach}fn {name}(memory: &[u8], {parameters}) -> (found: {kind})\n{{");
        } else if line.starts_with("(local $") {
            let more = names(&line, "local");
            out.push(format!("let mut m = Machine::enter(memory, &[{}], {});", locals.join(", "), more.len()));
            locals.extend(more);
        } else if word == "loop" {
            // A jump back drops what the stack holds above its height at the loop. The model only knows loops that start
            // and go on with an empty stack, where nothing is dropped, and has the proof show it.
            out.extend(["m.empty();".to_string(), "loop".to_string(), "{".to_string()]);
            blocks.push(Some(name));
        } else if word == "if" {
            out.push("if m.pop() != 0 {".to_string());
            blocks.push(None);
        } else if word == "end" {
            if blocks.pop().expect("a block is open").is_some() && last != "br" {
                println!("{}break;", " ".repeat(4 + 4 * depth));
            }
            depth -= 1;
            out.push("}".to_string());
        } else if word == "br" || word == "br_if" {
            let nearest = blocks.iter().rev().flatten().next();
            assert_eq!(nearest, Some(&name), "translate: {line} doesn't go to the nearest loop");
            out.push(if word == "br" { "m.empty(); continue;" } else { "if m.pop() != 0 { m.empty(); continue; }" }.to_string());
        } else if word == "return" {
            out.extend(leave(results));
        } else if word == "call" {
            let (parameters, given) = functions[&name];
            out.extend((0..parameters).rev().map(|i| format!("let a{i} = m.pop();")));
            out.push(format!("let ({}) = {name}(m.memory, {});", listed("b", given), listed("a", parameters)));
            out.extend((0..given).map(|i| format!("m.push(b{i});")));
        } else if word == "local.get" || word == "local.set" {
            let index = locals.iter().position(|local| *local == name).expect("the local is known");
            out.push(format!("m.{}({index});", word.replace('.', "_")));
        } else if word == "i32.const" {
            let value: i64 = name.parse().expect("a constant is a number");
            out.push(format!("m.i32_const({});", value as u32));
        } else if word == "unreachable" {
            out.push("m.unreachable();".to_string());
        } else if operand.is_none() && word.strip_prefix("i32.").is_some_and(|rest| KNOWN.contains(&rest)) {
            out.push(format!("m.{}();", word.replace('.', "_")));
        } else if line == ")" && !locals.is_empty() {
            if last != "unreachable" {
                out.extend(leave(results));
            }
            locals.clear();
        } else if let Some((given, function)) = line.strip_prefix("(export \"").and_then(|rest| rest.split_once("\" (func $")) {
            assert_eq!(given, function.trim_end_matches(')'), "translate: {line} gives a function another name");
            exported.push(given.to_string());
        } else {
            let known = ["(module", "(type", "(memory", "(export", ")"].contains(&word.as_str());
            assert!(known, "translate: {line} isn't known");
        }
        for piece in out {
            println!("{}{piece}", " ".repeat(4 + 4 * depth));
        }
        if line == ")" && results > 0 {
            println!("}}\n");
            results = 0;
        }
        last = word;
    }
}
