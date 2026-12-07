# User guide

- [Getting started](getting-started.md)
- [Language tour](language-tour.md)
- Standard library reference — to come
- [Fixing rejections](fixing-rejections.md)

## Writing examples

The gate checks every Markdown file under `docs/guide/` and under
`docs/manual/` (the Chinese language manual, which follows this convention
without a marker of its own), plus the repository's root `README.md` and
`README.zh-CN.md`. Articles under
`docs/articles/` and the essays in `docs/` are not checked: an article states
its results at the compiler revision it names. A `whitefoot` fence holds a
complete Whitefoot program in canonical layout, or one file of a module
program (below). Its info string selects the check:

- `whitefoot`: require the acceptance that `whitefootc --check` reports,
  without lowering, linking or running.
- `whitefoot run exit=N`: compile and link, then run with no arguments and
  require exit status `N`, from 0 through 255.
- `whitefoot reject RULE`: require a source rejection whose first diagnostic
  cites `RULE`.

Any form may add `file=NAME`, where `NAME` is a nonempty ASCII file name
containing only letters, digits, dots, hyphens or underscores, without
directories. The names `.` and `..` are not allowed. The default is
`example.wf`. This name appears in the diagnostic's locations; the line
numbers count from the start of the program, not from the Markdown file.

A module program has several files, one fence each. A fence with
`part=PATH` holds the file at `PATH`, a relative path of ASCII components
(letters, digits, dots, hyphens, underscores) joined by single `/`, with no
component `.` or `..`; it takes no `file=`. Consecutive `part=` fences that
only blank lines separate form one program, and a prose line between them
ends it. Only the first fence of the program states the outcome, and the check
writes the files to a fresh directory and reaches the verdict as the compiler
does for a directory with a `modules.wfg`: the graph is formed, every module's
records are read, every module is checked, and every entry is composed.
`run exit=N` builds the entry named `main`. The program has a `modules.wfg`
at its root, which is the directory of its files, unless the first fence
writes `root=DIR`, the directory below it that holds the `modules.wfg`; a
`package` binding then reaches the sibling files by `..`. A program that
cannot be read, such as a graph that lists a module whose files are not
written, is a failure of the example, and no verdict is compared with it.

A `reject` program may write `over=previous` on its first fence. It then
writes only the files it replaces, each a file the base program has and with
other bytes, and every other file, with the root, is the base's. The base is
the nearest earlier program in the Markdown file whose outcome is not
`reject`; a rejected program is never a base, so several rejected programs may
replace files of one accepted program. A multi-file program takes no
`whitefoot-output` fence.

A rejection block may be followed by a `whitefoot-output` fence, with only
blank lines between the two blocks. That fence holds the full expected
rejection text. The check compares it byte for byte, including its final
newline, with the text the compiler's command-line renderer prints. The
`whitefoot-output` marker takes no attributes.

Write fragments as `text` fences or inline code. Other fences, including
`sh`, `text` and fences with no info string, are not programs and are not
compiled. Those markers take no attributes: `sh foo=bar` and
`text file=example.wf` fail the check. An unknown attribute or two outcomes
on a `whitefoot` fence also fails it. Each failure names the Markdown file
and line.

Fences use at least three backticks or tildes. The closing fence uses the
same character, is at least as long as the opening fence, and has no info
string. Use spaces to indent fences inside lists or block quotes. The
check reports unsupported tab indentation in those containers.
