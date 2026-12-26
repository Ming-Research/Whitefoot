use crate::SourceId;

use super::{bundle, complete, generous_limits};
use crate::{LexOutcome, Lexeme, SourceIssueKind, TokenKind};

fn issue(source: &[u8]) -> (SourceIssueKind, u64, u64) {
    let source = bundle(&[("invalid.wf", source)]);
    match crate::lex(&source, generous_limits()) {
        LexOutcome::SourceIssue(issue) => (
            issue.kind(),
            issue.span().start().value(),
            issue.span().end().value(),
        ),
        outcome => panic!("expected source issue, got {outcome:?}"),
    }
}

#[test]
fn invalid_bytes_and_comment_markers_fail_without_a_partial_tape() {
    for (source, expected) in [
        (b"ok $ bad".as_slice(), SourceIssueKind::UnexpectedByte),
        (b"ok // no".as_slice(), SourceIssueKind::CommentPrefix),
        (b"ok\tbad".as_slice(), SourceIssueKind::InvalidSourceByte),
        (b"ok\rbad".as_slice(), SourceIssueKind::InvalidSourceByte),
        (b"ok \xff bad".as_slice(), SourceIssueKind::InvalidUtf8),
    ] {
        assert_eq!(issue(source).0, expected, "source={source:?}");
    }
}

#[test]
fn upper_word_underscore_fix_keeps_the_form1_byte() {
    let source = bundle(&[("name.wf", b"const MAX_SIZE: u32 = 8_u32;")]);
    let LexOutcome::SourceIssue(issue) = crate::lex(&source, generous_limits()) else {
        panic!("an upper word followed by underscore must reject");
    };
    assert_eq!(issue.kind().rule_id(crate::RuleSet::Active), "FORM-1");
    assert_eq!(issue.span().start().value(), 9);
    assert_eq!(issue.span().end().value(), 10);
    assert_eq!(
        issue.mechanical_fix(),
        Some("write this name in lower case as `max_size` [FORM-3]")
    );
    for bytes in [
        b"foo _".as_slice(),
        b"_MAX",
        b"123_",
        b"struct Bad_Name",
        b"enum Some_Thing",
        b"let value = Some_Name()",
        b"MAX_SIZE",
        b"constMAX_SIZE",
    ] {
        let source = bundle(&[("unrelated.wf", bytes)]);
        if let LexOutcome::SourceIssue(issue) = crate::lex(&source, generous_limits()) {
            assert_eq!(issue.mechanical_fix(), None);
        }
    }
    for bytes in [b"const\n  MAX_SIZE".as_slice(), b"const   MAX_SIZE"] {
        let source = bundle(&[("constant.wf", bytes)]);
        let LexOutcome::SourceIssue(issue) = crate::lex(&source, generous_limits()) else {
            panic!("constant underscore must remain a lexical defect");
        };
        assert_eq!(
            issue.mechanical_fix(),
            Some("write this name in lower case as `max_size` [FORM-3]")
        );
    }
}

#[test]
fn boolean_disjunction_fix_keeps_the_first_illegal_pipe() {
    // Neither source words nor quoted contents provide a grammar position
    // to raw lexical formation. The same spelling gets the same repair.
    for bytes in [
        b"a || b".as_slice(),
        b"forall a || b",
        b"forallx a || b",
        b"\"forall\" a || b",
        b"\"forall;\" a || b",
        b"forall; a || b",
    ] {
        let start = bytes
            .windows(2)
            .position(|pair| pair == b"||")
            .expect("the source contains a disjunction") as u64;
        let source = bundle(&[("bool.wf", bytes)]);
        let LexOutcome::SourceIssue(issue) = crate::lex(&source, generous_limits()) else {
            panic!("a pipe has no raw token spelling: {bytes:?}");
        };
        assert_eq!(issue.kind().rule_id(crate::RuleSet::Active), "FORM-1");
        assert_eq!(issue.span().start().value(), start);
        assert_eq!(issue.span().end().value(), start + 1);
        assert_eq!(
            issue.mechanical_fix(),
            Some(crate::diagnostic_repairs::BOOLEAN_DISJUNCTION_FIX),
            "source={bytes:?}"
        );
    }
    assert!(matches!(
        crate::lex(&bundle(&[("quoted.wf", b"\"||\"")]), generous_limits()),
        LexOutcome::Complete(_)
    ));
    let source = bundle(&[("pipe.wf", b"a | b")]);
    let LexOutcome::SourceIssue(issue) = crate::lex(&source, generous_limits()) else {
        panic!("a lone pipe also rejects");
    };
    assert_eq!(issue.mechanical_fix(), None);
}

#[test]
fn active_spec_pre_tree_defects_use_the_exact_specified_spans() {
    assert_eq!(issue(b"// comment"), (SourceIssueKind::CommentPrefix, 0, 2));
    assert_eq!(issue(b"/* comment"), (SourceIssueKind::CommentPrefix, 0, 2));
    // `/` now forms an operator token, so the comment-prefix guard is what
    // still decides `//` and `/*`. `!` occurs in exactly one token, the
    // compound `!=`; anywhere else it is a raw lexical defect at its own
    // byte, including a `!` that the next byte does not complete.
    assert_eq!(issue(b"!"), (SourceIssueKind::UnexpectedByte, 0, 1));
    assert_eq!(issue(b"a ! b"), (SourceIssueKind::UnexpectedByte, 2, 3));
    assert_eq!(issue(b"a !< b"), (SourceIssueKind::UnexpectedByte, 2, 3));
    assert!(matches!(
        crate::lex(&bundle(&[("valid.wf", b"a != b")]), generous_limits()),
        LexOutcome::Complete(_)
    ));
    assert_eq!(issue(b"\0"), (SourceIssueKind::InvalidSourceByte, 0, 1));
    assert_eq!(issue(b"\x7f"), (SourceIssueKind::InvalidSourceByte, 0, 1));

    for (source, expected) in [
        (
            b"\"\\\xc2\xa2\"".as_slice(),
            (SourceIssueKind::InvalidTextEscape, 1, 4),
        ),
        (
            b"\"\\\xe2\x98\x83\"".as_slice(),
            (SourceIssueKind::InvalidTextEscape, 1, 5),
        ),
        (
            b"\"\\\xf0\x9f\x98\x80\"".as_slice(),
            (SourceIssueKind::InvalidTextEscape, 1, 6),
        ),
        (
            b"\"\\\xff\"".as_slice(),
            (SourceIssueKind::InvalidUtf8, 2, 3),
        ),
        (
            b"\"\\\xc2\"".as_slice(),
            (SourceIssueKind::InvalidUtf8, 2, 3),
        ),
    ] {
        assert_eq!(issue(source), expected, "source={source:?}");
    }
    assert_eq!(
        issue(b"\xe2\x98\x83"),
        (SourceIssueKind::UnexpectedByte, 0, 3)
    );
    assert_eq!(
        issue(b"\"\xe2\x98\x83\""),
        (SourceIssueKind::InvalidTextByte, 1, 4)
    );
}

#[test]
fn malformed_prefixed_names_report_the_marker() {
    assert_eq!(issue(b"@"), (SourceIssueKind::MissingLabelName, 0, 1));
    assert_eq!(issue(b"@9"), (SourceIssueKind::MissingLabelName, 0, 1));
}

/// `'` opens a character form [GRAM-1]: a candidate with no closing quote is
/// unterminated from its opening quote through end of source, and its
/// interior follows the STRING interior's lexical clauses with `'` as its
/// own quote [DIAG-1]. The v0.60 through v0.78 verdict, an unexpected byte
/// citing FORM-1, is rewritten rather than deleted because the inputs still
/// have a defined verdict, a different one.
#[test]
fn an_apostrophe_opens_a_character_form() {
    assert_eq!(issue(b"'"), (SourceIssueKind::UnterminatedText, 0, 1));
    assert_eq!(issue(b"'region"), (SourceIssueKind::UnterminatedText, 0, 7));
    assert_eq!(
        issue(b"a 'Upper"),
        (SourceIssueKind::UnterminatedText, 2, 8)
    );
    assert_eq!(SourceIssueKind::UnterminatedText.rule_id(crate::RuleSet::Active), "FORM-5");
    // Each quoted form escapes its own quote and not the other's.
    assert_eq!(
        issue(br#"'\"'_u8"#),
        (SourceIssueKind::InvalidTextEscape, 1, 3)
    );
    assert_eq!(
        issue(br#""\'""#),
        (SourceIssueKind::InvalidTextEscape, 1, 3)
    );
    assert_eq!(
        issue(br"'\x09'_u8"),
        (SourceIssueKind::InvalidTextEscape, 1, 3)
    );
    assert_eq!(issue(br"'\n\n"), (SourceIssueKind::UnterminatedText, 0, 5));
    assert_eq!(
        issue(b"'\\n\n'_u8"),
        (SourceIssueKind::InvalidTextByte, 3, 4)
    );
    for source in [
        b"'a'_u8".as_slice(),
        b"'\\''_u8",
        b"'\"'_u32",
        b"'\\u{e9}'_u32",
        b"'\\t'_u8",
        b"'\\r'_u32",
        b"\"\\t\\r\"",
        b"'ab'_i32",
        b"\"\\u{e9}\"",
    ] {
        let LexOutcome::Complete(lexed) =
            crate::lex(&bundle(&[("text.wf", source)]), generous_limits())
        else {
            panic!("{source:?} forms one token");
        };
        assert_eq!(lexed.token_count(), 1, "{source:?}");
    }
}

#[test]
fn strings_reject_unknown_escapes_raw_controls_unicode_and_eof() {
    assert_eq!(issue(br#""bad\x""#).0, SourceIssueKind::InvalidTextEscape);
    assert_eq!(issue(b"\"bad\n\"").0, SourceIssueKind::InvalidTextByte);
    assert_eq!(
        issue("\"snowman ☃\"".as_bytes()).0,
        SourceIssueKind::InvalidTextByte
    );
    assert_eq!(
        issue(b"\"unterminated").0,
        SourceIssueKind::UnterminatedText
    );
    assert_eq!(issue(b"\"bad \\ ").0, SourceIssueKind::InvalidTextEscape);
}

#[test]
fn noncanonical_spacing_and_terminal_lfs_remain_complete_lexical_inputs() {
    for source in [
        b"fn  name".as_slice(),
        b"fn name\n\n".as_slice(),
        b"fn name".as_slice(),
        b"\n\n\n".as_slice(),
        b"".as_slice(),
    ] {
        let source = bundle(&[("layout.wf", source)]);
        assert!(matches!(
            crate::lex(&source, generous_limits()),
            LexOutcome::Complete(_)
        ));
    }
}

#[test]
fn source_boundaries_prevent_cross_file_tokens() {
    let source = bundle(&[("one.wf", b"foo"), ("two.wf", b".wrap")]);
    let lexed = complete(&source);
    let first = lexed.source_lexemes(SourceId::from_ordinal(0)).unwrap();
    let second = lexed.source_lexemes(SourceId::from_ordinal(1)).unwrap();
    assert!(matches!(
        first,
        [Lexeme::Token(token)] if token.kind() == TokenKind::LowerWordForm
    ));
    assert!(matches!(
        second,
        [Lexeme::Token(dot), Lexeme::Token(word)]
            if dot.kind() == TokenKind::Dot && word.kind() == TokenKind::LowerWordForm
    ));
}

#[test]
fn every_complete_source_is_reconstructible_byte_for_byte() {
    let inputs = [
        ("empty.wf", b"".as_slice()),
        (
            "forms.wf",
            b"fn  x(p: &[T], q: &T) -> result: unit\n".as_slice(),
        ),
        ("strings.wf", br#"doc "a\\b\n";"#.as_slice()),
    ];
    let source = bundle(&inputs);
    let lexed = complete(&source);
    for (source_id, file) in source.iter() {
        let mut cursor = 0_u64;
        let mut rebuilt = Vec::new();
        for lexeme in lexed.source_lexemes(source_id).unwrap() {
            let span = lexeme.span();
            assert_eq!(span.source(), source_id);
            assert_eq!(span.start().value(), cursor);
            assert!(span.end() > span.start());
            assert!(span.end().value() <= file.byte_len());
            cursor = span.end().value();
            rebuilt.extend_from_slice(source.span_bytes(span).expect("a lexeme of this bundle"));
        }
        assert_eq!(cursor, file.byte_len());
        assert_eq!(rebuilt, file.bytes());
    }
}

#[test]
fn repeated_scans_are_deterministic() {
    let source = bundle(&[("repeat.wf", b"@label p.field iadd.checked -1_i64\n")]);
    let render = |lexed: &crate::LexedBundle| {
        lexed
            .lexemes()
            .iter()
            .map(|lexeme| {
                let kind = match lexeme {
                    Lexeme::Token(token) => format!("t:{:?}", token.kind()),
                    Lexeme::Trivia(trivia) => format!("v:{:?}", trivia.kind()),
                };
                (
                    lexeme.span().start().value(),
                    lexeme.span().end().value(),
                    kind,
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(render(&complete(&source)), render(&complete(&source)));
}

#[test]
fn every_single_top_level_byte_has_a_controlled_lossless_outcome() {
    for byte in 0_u8..=u8::MAX {
        let bytes = [byte];
        let source = bundle(&[("byte.wf", &bytes)]);
        // The five operator bytes each form a suffix-free operator token on
        // their own; a lone `!` does not, because it exists only inside `!=`.
        let expected_complete = byte.is_ascii_alphanumeric()
            || matches!(
                byte,
                b' ' | b'\n'
                    | b'('
                    | b')'
                    | b'{'
                    | b'}'
                    | b'['
                    | b']'
                    | b'<'
                    | b'>'
                    | b','
                    | b':'
                    | b';'
                    | b'.'
                    | b'='
                    | b'&'
                    | b'^'
                    | b'+'
                    | b'-'
                    | b'*'
                    | b'/'
                    | b'%'
            );
        match (expected_complete, crate::lex(&source, generous_limits())) {
            (true, LexOutcome::Complete(lexed)) => {
                let rebuilt: Vec<_> = lexed
                    .lexemes()
                    .iter()
                    .flat_map(|lexeme| {
                        source
                            .span_bytes(lexeme.span())
                            .expect("a lexeme of this bundle")
                            .iter()
                            .copied()
                    })
                    .collect();
                assert_eq!(rebuilt, bytes, "byte=0x{byte:02x}");
            }
            (false, LexOutcome::SourceIssue(_)) => {}
            (expected, outcome) => {
                panic!("wrong byte outcome for 0x{byte:02x}; complete={expected}: {outcome:?}");
            }
        }
    }
}

#[test]
fn every_single_string_interior_byte_has_a_controlled_outcome() {
    for byte in 0_u8..=u8::MAX {
        let bytes = [b'"', byte, b'"'];
        let source = bundle(&[("string-byte.wf", &bytes)]);
        let expected_complete = matches!(byte, 0x20..=0x7e) && !matches!(byte, b'"' | b'\\');
        match (expected_complete, crate::lex(&source, generous_limits())) {
            (true, LexOutcome::Complete(lexed)) => {
                let rebuilt: Vec<_> = lexed
                    .lexemes()
                    .iter()
                    .flat_map(|lexeme| {
                        source
                            .span_bytes(lexeme.span())
                            .expect("a lexeme of this bundle")
                            .iter()
                            .copied()
                    })
                    .collect();
                assert_eq!(rebuilt, bytes, "byte=0x{byte:02x}");
            }
            (false, LexOutcome::SourceIssue(_)) => {}
            (expected, outcome) => {
                panic!("wrong string outcome for 0x{byte:02x}; complete={expected}: {outcome:?}");
            }
        }
    }
}

#[test]
fn each_closed_string_escape_is_a_complete_exact_partition() {
    for bytes in [
        b"\"\\\\\"".as_slice(),
        b"\"\\\"\"".as_slice(),
        b"\"\\n\"".as_slice(),
    ] {
        let source = bundle(&[("escape.wf", bytes)]);
        let lexed = complete(&source);
        assert!(matches!(
            lexed.lexemes(),
            [Lexeme::Token(token)] if token.kind() == TokenKind::StringForm
        ));
        assert_eq!(
            source
                .span_bytes(lexed.lexemes()[0].span())
                .expect("a lexeme of this bundle"),
            bytes
        );
    }
}

#[test]
fn numeric_candidates_are_never_converted_or_canonicalized() {
    let mut huge = vec![b'9'; 16_384];
    huge.extend_from_slice(b"_i64");
    let inputs = [
        b"-2147483648_i32".as_slice(),
        b"-0_i32".as_slice(),
        b"01_i32".as_slice(),
        b"0_T".as_slice(),
        b"1_T".as_slice(),
        b"42".as_slice(),
        b"1.00_f64".as_slice(),
        b"1.0e-999999_f64".as_slice(),
        b"1.0E2_f64".as_slice(),
        b"1._f64".as_slice(),
        b"1.0e_f64".as_slice(),
        b"1.0e+2_f64".as_slice(),
        huge.as_slice(),
    ];
    for bytes in inputs {
        let source = bundle(&[("number.wf", bytes)]);
        let lexed = complete(&source);
        assert!(matches!(
            lexed.lexemes(),
            [Lexeme::Token(token)] if token.kind() == TokenKind::NumberForm
        ));
        assert_eq!(
            source
                .span_bytes(lexed.lexemes()[0].span())
                .expect("a lexeme of this bundle"),
            bytes
        );
    }
}

#[test]
fn failures_and_tokens_never_continue_across_source_boundaries() {
    for inputs in [
        [("one.wf", b"-".as_slice()), ("two.wf", b"1_i64".as_slice())],
        [
            ("one.wf", b"\"open".as_slice()),
            ("two.wf", b"\"".as_slice()),
        ],
        [
            ("one.wf", b"foo.".as_slice()),
            ("two.wf", b"wrap".as_slice()),
        ],
    ] {
        let source = bundle(&inputs);
        match crate::lex(&source, generous_limits()) {
            LexOutcome::SourceIssue(issue) => {
                assert_eq!(issue.span().source(), SourceId::from_ordinal(0));
            }
            LexOutcome::Complete(lexed) => {
                assert!(lexed.source_lexemes(SourceId::from_ordinal(0)).is_some());
                assert!(lexed.source_lexemes(SourceId::from_ordinal(1)).is_some());
            }
            outcome => panic!("unexpected boundary outcome: {outcome:?}"),
        }
    }
}

#[test]
fn source_issue_selection_follows_bundle_then_byte_order() {
    let source = bundle(&[("first.wf", b"ok $ \xff"), ("second.wf", b"\xff")]);
    match crate::lex(&source, generous_limits()) {
        LexOutcome::SourceIssue(issue) => {
            assert_eq!(issue.span().source(), SourceId::from_ordinal(0));
            assert_eq!(issue.span().start().value(), 3);
            assert_eq!(issue.kind(), SourceIssueKind::UnexpectedByte);
        }
        outcome => panic!("expected ordered source issue, got {outcome:?}"),
    }
}
