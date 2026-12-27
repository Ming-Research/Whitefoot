        if std::env::var("WF_STUDY").as_deref() == Ok("on") {
            use super::calls::{collect_statement_calls, strongly_connected_components};
            let mut graph = vec![Vec::new(); functions.len()];
            let mut count = 0;
            let mut edges = 0;
            let mut rows = String::new();
            for f in executable_functions.iter().map(|id| &functions[id.0 as usize]) {
                let Some(body) = &f.body else { continue };
                count += 1;
                let mut calls = vec![];
                collect_statement_calls(f.id, body, &mut calls);
                let id = f.id.0 as usize;
                for c in calls {
                    graph[id].push(c.callee.0 as usize);
                    edges += 1;
                }
                let actuals = f.function_actuals.iter().map(|a| a.0).collect::<Vec<_>>();
                rows.push_str(&format!("BODY {} {} {} {actuals:?} {:?}\n",
                    crate::semantic::kernel::sources::study::key(f), self.types.declarations.module_symbol_base(f.declaration, &f.name), f.waiting.waits, graph[id]));
            }
            let mut cycles = vec![];
            for component in strongly_connected_components(&graph) {
                if component.len() > 1 || graph[component[0]].contains(&component[0]) {
                    cycles.push(component.len());
                }
            }
            eprintln!("BEGIN_GRAPH {count} {edges} {cycles:?}\n{rows}END_GRAPH");
        }
