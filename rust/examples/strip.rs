//! Prints the functions of rust/model/text.rs without their proof, which leaves the lines that translate.rs makes of the program.

/// A line that only names a value for the proof.
fn is_ghost(line: &str) -> bool {
    line.trim_start().starts_with("let ghost ") && line.ends_with(';') && line.matches(';').count() == 1
}

fn main() {
    let text = std::io::read_to_string(std::io::stdin()).expect("the proof can be read");
    let mut inside = false;
    // The line that ends what is being left out.
    let mut until: Option<String> = None;
    for line in text.lines() {
        inside |= line.starts_with("pub fn ");
        if !inside {
            continue;
        }
        let word = line.trim_start();
        let indent = &line[..line.len() - word.len()];
        if let Some(end) = &until {
            if line == end {
                if line.ends_with('{') {
                    println!("{line}");
                }
                until = None;
            }
        } else if word == "proof {" {
            until = Some(format!("{indent}}}"));
        } else if ["requires", "ensures", "invariant", "invariant_except_break"].contains(&word) || word.starts_with("decreases ") {
            // The clauses stand one step further in than the brace after them.
            until = Some(format!("{}{{", &indent[4..]));
        } else if !is_ghost(line) {
            println!("{line}");
        }
        if line == "}" {
            println!();
            inside = false;
        }
    }
}
