# Whitefoot's canonical all-tests entry point: compiler checks and tests, the
# complete native conformance adapter, conformance structure and coverage,
# and specification/archive identity.
# The adapter prints its current tally rather than baking a count into this
# file.

PY := python3 -B
CHECK_RUN := perl $(CURDIR)/.github/run-check.pl
# Everything built or measured outside the checkout is written under this
# root, and no path any developer's machine happens to have is encoded in it:
# the default is the system temporary directory, which every supported host
# already defines. macOS exports TMPDIR with a trailing slash, so the trailing
# slash is stripped and the shell spellings elsewhere (`${TMPDIR:-/tmp}`) at
# worst produce a harmless doubled separator. Set the variable to keep the
# work somewhere durable: a temporary directory may be cleared on reboot.
WHITEFOOT_SCRATCH_ROOT ?= $(patsubst %/,%,$(if $(TMPDIR),$(TMPDIR),/tmp))/whitefoot
# Two checkouts on one machine keep their own scratch directories: this one's
# name ends in the checksum of the repository's path.
CHECKOUT_ID := $(shell printf '%s' '$(CURDIR)' | cksum | cut -d ' ' -f 1)
RESEARCH_TEST_TMP := $(WHITEFOOT_SCRATCH_ROOT)/whitefoot-research-tests-tmp-$(CHECKOUT_ID)
RESEARCH_CARGO_TARGET := $(WHITEFOOT_SCRATCH_ROOT)/whitefoot-research-tests-target-$(CHECKOUT_ID)

# One group inventory for local execution and the hosted correctness matrix.
# The _check-<group> recipes below own the commands on both paths. CI reads
# check-groups (and check-parts, for the groups it runs in parts) and invokes
# check-group; it keeps no second command inventory.
CHECK_GROUPS := static unit corpus runtime

# A group may also be run as parts that together run what the whole group runs
# once, each part compiling for itself. The parts are named here and nowhere
# else, with no host in the list: which host runs the parts and which the whole
# group is the workflow's choice (.github/gate-matrix.sh). A part is `I/N` of
# the unit tests by shared setup, recorded seconds and sorted name, `walk-I/N`
# of the conformance walk and changed-path receipt coverage,
# the shared proof-receipt test alone (`receipts`) or every other test
# (`rest`); `all` is the whole group, which every group accepts and `make
# check` runs. .github/shard-tests.pl runs the parts.
CHECK_SHARDS_unit := 1/5 2/5 3/5 4/5 5/5
CHECK_SHARDS_corpus := walk-1/2 walk-2/2 receipts rest
SHARD ?= all

# A command that waits for the host's LLVM toolchain, which the workflow
# installs while a job compiles (.github/host-toolchain.sh); nothing on a host
# that has it already. A group that compiles first (CHECK_COMPILES_FIRST) runs
# it where its tests begin, so the install overlaps the compile; any other
# group runs it before its stage starts, so the wait is not part of the stage's
# time.
TOOLCHAIN_READY ?= :
CHECK_COMPILES_FIRST := unit corpus
ifeq ($(strip $(CHECK_GROUPS)),)
$(error the correctness group inventory must not be empty)
endif

# Where the stage table is assembled. A gate nobody can profile is a gate that
# silently grows: `check` times each stage and ends with the breakdown, so a
# stage that doubled is visible in the run that doubled it rather than a month
# later. `make -C compiler check` prints its own breakdown the same way.
STAGE_DIR := $(WHITEFOOT_SCRATCH_ROOT)/whitefoot-gate-stages-$(CHECKOUT_ID)

# Keep an unexpected executable stop from leaving a large core artifact in the
# gate workspace. Such a stop fails the adapter; it is never a corpus verdict.
NO_CORE_DUMPS := ulimit -c 0;

check:
	@$(CHECK_RUN) gate $(MAKE) --no-print-directory _check

_check:
	@mkdir -p "$(STAGE_DIR)"
	@: > "$(STAGE_DIR)/summary"
	@echo "correctness groups: $(CHECK_GROUPS)"
	@for group in $(CHECK_GROUPS); do \
		started=$$(date +%s); \
		$(MAKE) --no-print-directory check-group GROUP="$$group" || exit 1; \
		printf '%-28s %6d s\n' "$$group" "$$(( $$(date +%s) - started ))" \
			>> "$(STAGE_DIR)/summary"; \
	done
	@echo ""
	@echo "stage wall, this run:"
	@cat "$(STAGE_DIR)/summary"
	@echo "== WHITEFOOT ALL TESTS GREEN =="

# JSON is consumed directly by the GitHub Actions matrix. This is a view of
# CHECK_GROUPS, not generated source or another list to maintain. It stays a
# list of group names: the wf-agents engine runs main's gate.yml against a
# commit's Makefile, so a change to this output would break the check of the
# very commit that makes it.
check-groups:
	@printf '['; separator=''; \
	for group in $(CHECK_GROUPS); do \
		printf '%s"%s"' "$$separator" "$$group"; separator=,; \
	done; printf ']\n'

# The parts of the groups, for the workflow that runs a group in parts (a view
# of CHECK_GROUPS and CHECK_SHARDS_*, as check-groups is of CHECK_GROUPS): one
# object for each part of a split group and one `all` object for each group
# that is not split, in the group order. A part's job name is the group and the
# part with no `/`, which no file or artifact name may hold.
check-parts:
	@printf '['; separator=''; \
	for entry in $(foreach group,$(CHECK_GROUPS),$(if $(CHECK_SHARDS_$(group)),$(foreach shard,$(CHECK_SHARDS_$(group)),$(group):$(shard)),$(group):all)); do \
		group=$${entry%%:*}; shard=$${entry#*:}; name=$$group; \
		test "$$shard" = all || name=$$(printf '%s %s' "$$group" "$$shard" | sed 's|-| |; s|/| of |'); \
		printf '%s{"group":"%s","shard":"%s","name":"%s"}' "$$separator" "$$group" "$$shard" "$$name"; separator=,; \
	done; printf ']\n'

# The stage label of a part tells its kind (check/unit-shard, check/corpus-walk,
# check/corpus-receipts, check/corpus-rest), so that each kind has its own time
# budget.
check-group:
	@$(if $(and $(filter 1,$(words $(GROUP))),$(filter $(CHECK_GROUPS),$(GROUP))),:,$(error GROUP must name one correctness group from: $(CHECK_GROUPS)))
	@$(if $(and $(filter 1,$(words $(SHARD))),$(filter all $(CHECK_SHARDS_$(GROUP)),$(SHARD))),:,$(error SHARD must be all or a part of $(GROUP): $(CHECK_SHARDS_$(GROUP))))
	@$(if $(filter $(GROUP),$(CHECK_COMPILES_FIRST)),,$(TOOLCHAIN_READY))
	@$(CHECK_RUN) "check/$(GROUP)$(if $(filter all,$(SHARD)),,-$(if $(findstring walk-,$(SHARD)),walk,$(if $(findstring /,$(SHARD)),shard,$(SHARD))))" \
		$(MAKE) --no-print-directory "_check-$(GROUP)" SHARD="$(SHARD)"

.PHONY: _check-unit
# Keep the cold hosted build, libtest listing and exact run on the same
# optimized profile without paying for local ThinLTO on each Linux part.
ifeq ($(RUNNER_ENVIRONMENT):$(RUNNER_OS),github-hosted:Linux)
ifneq ($(SHARD),all)
_check-unit: export CARGO_PROFILE_GATE_LTO := off
endif
ifeq ($(SHARD),1/5)
# The shared corpus part's smaller cold build more than pays for the slower run.
_check-unit: export CARGO_PROFILE_GATE_OPT_LEVEL := s
endif
endif
_check-unit:
	@$(MAKE) -C compiler test-build-unit
	@$(TOOLCHAIN_READY)
	@$(MAKE) -C compiler test-unit SHARD="$(SHARD)"

.PHONY: _check-corpus
# Local ThinLTO costs each hosted Linux part more build than it saves in tests
# (research/investigations/test-economy/unit-and-receipt-job-costs.md,
# "ThinLTO off for the corpus parts").
ifeq ($(RUNNER_ENVIRONMENT):$(RUNNER_OS),github-hosted:Linux)
ifneq ($(SHARD),all)
_check-corpus: export CARGO_PROFILE_GATE_LTO := off
endif
endif
_check-corpus:
	@$(MAKE) -C compiler test-build-corpus
	@$(TOOLCHAIN_READY)
	@$(MAKE) -C compiler test-corpus SHARD="$(SHARD)"

.PHONY: _check-runtime
_check-runtime:
	@$(MAKE) -C compiler -j"$$(getconf _NPROCESSORS_ONLN)" completion-test-images
	@$(MAKE) -C compiler completion-test

# AGENTS.md is the repository's agent entry point and carries its project rules.
# Both entry points collect failures in one shell. Only the full group
# includes the extra checks and lint, which has its own runner in compiler/.
STATIC_STAGES := repository-invariants test-fast-state test-change-scope spec-archives spec-form reference-table readme-translation spec-prose-integrity guidance source-size design-lint safety-claims
.PHONY: _check-static
static _check-static:
	@failed=; pending=; parallel=$${WHITEFOOT_PARALLEL_STATIC:-}; unset WHITEFOOT_PARALLEL_STATIC; \
	run_stage() { \
		label=$$1; shift; \
		if [ "$$parallel" = 1 ]; then \
			"$$@" & pending="$$pending $$!:$$label"; \
		else "$$@" || failed="$$failed $$label"; fi; \
	}; \
	$(SELECT_REVIEW_BASE_SH) || base=; \
	for stage in $(STATIC_STAGES) $(if $(filter _check-static,$@),conformance performance-instrument rust-format); do \
		run_stage "$$stage" $(CHECK_RUN) "$$stage" $(MAKE) --no-print-directory "$$stage" REVIEW_BASE="$$base" STATIC_BASE_SELECTED=1; \
	done; \
	if [ "$@" = _check-static ]; then \
		run_stage compiler/lint $(MAKE) -C compiler lint; \
	fi; \
	for job in $$pending; do wait "$${job%%:*}" || failed="$$failed $${job#*:}"; done; \
	if [ -n "$$failed" ]; then echo "Failed stages:$$failed" >&2; exit 1; fi

.PHONY: rust-format
rust-format:
	@$(MAKE) -C compiler format

# The checks that compare the branch with main read one base: the merge base of
# origin/main and HEAD, chosen by .github/merge-base.sh the same way locally and
# in CI and named in each stage's output. `static` chooses it once and passes it
# to its stages as REVIEW_BASE; a stage run alone chooses it itself. The
# specification's readiness check prefers DESIGN_REVIEW_BASE, which CI sets from
# the event (a push to main is compared with its previous tip) and which is
# empty locally. No check reads the local branch main.
REVIEW_BASE ?=
DESIGN_REVIEW_BASE ?=
# A failed lookup must not let either comparison retry against a moving ref.
SELECT_REVIEW_BASE_SH = base='$(REVIEW_BASE)'; \
	if [ -n "$$base" ]; then echo "review base: $$base (given to this stage)" >&2; \
	elif [ "$(STATIC_BASE_SELECTED)" = 1 ]; then \
		echo "$@: skipping comparison because REVIEW_BASE is unavailable" >&2; false; \
	else base=$$(sh .github/merge-base.sh); fi
REVIEW_BASE_SH = $(SELECT_REVIEW_BASE_SH) || exit 1
DESIGN_BASE_SH = base='$(DESIGN_REVIEW_BASE)'; \
	if [ -n "$$base" ]; then echo "design review base: $$base (set by CI for the event)" >&2; \
	else $(REVIEW_BASE_SH); fi

# The design tree is in the wf-agents engine's form (`design/decisions/`), and
# the engine checks that form before it merges a work. `design/skill/lint.py`
# reads only the older form (`design/language.md`, `design/compiler.md` and
# their directories), and no file of it is left: given those trees it would
# fail on their missing root nodes, and with --require-approval it would ask
# an old-form change log for an entry naming every removed node. So
# design-lint runs only the skill's own tests, and design-ready only the
# specification log's readiness, against DESIGN_BASE_SH's base, and that no
# design change log is made again; both pass with no older node file left.
# The old tree's change log is frozen in `archive/design-log.md`: a change to
# the design tree is recorded by its decisions and by git history, and no
# build or check reads `archive/`.
design-lint:
	@$(call self_test,$(PY) -m unittest discover -s design/skill -p test_lint.py)

design-log-archived:
	@if [ -e design/log.md ]; then \
		echo "design/log.md is archived (archive/design-log.md); record a design tree change in design/decisions and git history, and drop this file" >&2; \
		exit 1; \
	fi

design-ready: design-log-archived
	@$(DESIGN_BASE_SH); \
	sh .github/check-spec-archives.sh --require-approval "$$base"

# Each recipe has its own temporary state. Start the long tests first.
# Keep the inventory together so the direct and hosted checks agree.
INVARIANTS := proof locks junit checks cache files workflows scope tools
# Hosted runs leave DIRECT_OMIT empty. In a direct run direct-static.sh
# names only script self-tests. The checks of repository data still run.
self_test = $(if $(filter $(DIRECT_OMIT),$(notdir $(filter %.sh %.py %.pl,$(1)))),:,$(1))
INVARIANT_TARGETS := $(addprefix _repository-,$(INVARIANTS))
.PHONY: $(INVARIANT_TARGETS)
repository-invariants:
	@$(MAKE) --no-print-directory -k -j$(if $(filter 1,$(WHITEFOOT_PARALLEL_INVARIANTS)),9,3) $(INVARIANT_TARGETS)

_repository-proof:
	@$(call self_test,bash .github/test-proof-check.sh)

_repository-checks:
	@$(call self_test,sh .github/test-run-check.sh)

_repository-cache:
	@$(call self_test,bash .github/test-measure-build-cache.sh)

_repository-locks:
	@if [ "$$(uname -s)" = Linux ]; then $(call self_test,$(PY) .github/test-measure-lock.py); fi

_repository-junit:
	@$(call self_test,$(PY) .github/junit.py --self-test)

_repository-tools:
	@$(call self_test,sh .github/host-toolchain.sh --self-test)
	@$(call self_test,$(PY) .github/check-research-inputs.py --self-test)
	@$(PY) .github/check-research-inputs.py
	@$(call self_test,$(PY) .github/check-measure-declaration.py --self-test)
	@$(PY) .github/check-measure-declaration.py
	@$(call self_test,bash .github/test-measurement-details.sh)

_repository-workflows:
	@$(call self_test,$(PY) .github/measure-firn.py --self-test)
	@$(call self_test,$(PY) .github/recompute-time-budgets.py --self-test)
	@$(call self_test,perl .github/shard-tests.pl --self-test)
	@$(call self_test,sh .github/test-gate-matrix.sh)
	@$(call self_test,sh .github/test-static.sh)
	@$(call self_test,$(PY) .github/test-direct-check.py)
	@# The self-tests build their own fixture repositories, so they must not read
	@# the batch an engine check names in WHITEFOOT_LOT_MANIFEST; a value that no
	@# fixture satisfies makes a self-test that reads it fail.
	@$(call self_test,WHITEFOOT_LOT_MANIFEST=not-a-batch sh .github/merge-base.sh --self-test)
	@$(call self_test,WHITEFOOT_LOT_MANIFEST=not-a-batch sh .github/test-merge-base.sh)

_repository-scope:
	@$(call self_test,sh .github/test-gate-scope.sh)
	@$(call self_test,sh .github/test-completion-scratch.sh)
	@$(call self_test,sh .github/test-gate-both-platforms.sh)
	@$(call self_test,sh .github/test-compiler-release-retention.sh)
	@$(call self_test,bash .github/test-check-runtime-frames.sh)
	@$(call self_test,$(PY) .github/toolchain/corpus-windows.py --self-test)

_repository-files:
	@$(call self_test,perl .github/check-english.pl --self-test)
	@perl .github/check-english.pl
	@$(call self_test,perl .github/check-manual-size.pl --self-test)
	@perl .github/check-manual-size.pl
	@test -s AGENTS.md || { echo "AGENTS.md missing" >&2; exit 1; }
	@mac_home="$$(printf '/%s/' Users)"; \
	linux_home="$$(printf '/%s/' home)"; \
	encoded_home="$$(printf -- '-%s-' Users)"; \
	windows_home="$$(printf '\\%s\\' Users)"; \
	matches="$$(git grep -a -l -F -e "$$mac_home" -e "$$linux_home" -e "$$encoded_home" -e "$$windows_home" -- . || { status=$$?; test "$$status" -eq 1 || exit "$$status"; })" || exit 1; \
	name_matches="$$(git ls-files | grep -F -e "$$mac_home" -e "$$linux_home" -e "$$encoded_home" -e "$$windows_home" || { status=$$?; test "$$status" -eq 1 || exit "$$status"; })" || exit 1; \
	if test -n "$$matches$$name_matches"; then \
		echo "repository invariants: tracked content or filenames contain a personal home path:" >&2; \
		test -z "$$matches" || echo "$$matches" >&2; \
		test -z "$$name_matches" || echo "$$name_matches" >&2; \
		exit 1; \
	fi
# A personal home path is not the only way a developer's own machine leaks
# into the tree: a bare directory name does it too, and reads as a convention
# every reader is expected to have. The one that got in was a local
# antivirus skip folder used as the default scratch root; the scratch root is
# now the system temporary directory, which every host defines for itself.
# The name is spelled here as a concatenation so this rule does not match
# itself. `archive/` is frozen and keeps its historical text.
	@local_dir="$$(printf '%s_%s_%s' do not scan)"; \
	matches="$$(git grep -a -l -F -e "$$local_dir" -- . ':(exclude)archive' || { status=$$?; test "$$status" -eq 1 || exit "$$status"; })" || exit 1; \
	name_matches="$$(git ls-files -- . ':(exclude)archive' | grep -F -e "$$local_dir" || { status=$$?; test "$$status" -eq 1 || exit "$$status"; })" || exit 1; \
	if test -n "$$matches$$name_matches"; then \
		echo "repository invariants: tracked content or filenames encode a local machine directory name; no directory of any developer's own machine belongs in the repository:" >&2; \
		test -z "$$matches" || echo "$$matches" >&2; \
		test -z "$$name_matches" || echo "$$name_matches" >&2; \
		exit 1; \
	fi

# Check the input times for hosted builds and the per-work builds on the
# local machine. This stage has its own time budget.
test-fast-state:
	@$(call self_test,$(PY) .github/actions/fast-cache/test_input_times.py)
	@$(call self_test,bash .github/test-fast-state.sh)

# The test of .github/change-scope.sh, which decides whether sanitizers.yml
# and io-hosts.yml check a change, and of its table against what their jobs
# read. It is a stage of its own, so that its time is budgeted apart from
# repository-invariants'.
test-change-scope:
	@$(call self_test,sh .github/test-change-scope.sh)

# The specification names no version: its version is derived from the change
# log, an amendment adds an entry there and no archive, and released archives
# are never edited. The script compares with the review base above, which is
# what a merge would change in main; a branch behind main is not charged with
# main's newer archives or entries.
spec-archives:
	@$(call self_test,sh .github/spec-version.sh --self-test)
	@$(call self_test,sh .github/check-spec-archives.sh --self-test)
	@$(REVIEW_BASE_SH); \
	sh .github/check-spec-archives.sh "$$base"

# Check the rule form, grammar and tables, host records, and that a case
# only rejects by a rule that can reject.
spec-form:
	@$(call self_test,$(PY) .github/check-spec-form.py --self-test)
	@$(PY) .github/check-spec-form.py

# tests/conformance/reference-table.jsonl says which case covers each way an
# event can end a reference [REF-2]; its head comment defines it. This holds it
# to the specification and the manifest, and names what is missing.
# The first command is the checker's own tests.
reference-table:
	@$(call self_test,$(PY) .github/check-reference-table.py --self-test)
	@$(PY) .github/check-reference-table.py

# README.zh-CN.md translates README.md, so a merge that changes one of them
# changes both (AGENTS.md). Like spec-archives, the script compares with the
# review base.
readme-translation:
	@$(call self_test,sh .github/check-readme-translation.sh --self-test)
	@$(REVIEW_BASE_SH); \
	sh .github/check-readme-translation.sh "$$base"

# Cited review items and entry-document paths resolve; this reads references
# only, never the guidance's meaning.
guidance:
	@$(call self_test,$(PY) .github/check-guidance.py --self-test)
	@$(PY) .github/check-guidance.py

# docs/safety-claims.md names, per safety claim, specification rules and
# conformance cases. This reads the page, the specification, the manifest and
# its coverage annotations, and fails when a rule, case, verdict, quotation or
# make target the page names no longer matches; it runs no compiler. The first
# command is the checker's own tests.
safety-claims:
	@$(call self_test,$(PY) .github/check-safety-claims.py --self-test)
	@$(PY) .github/check-safety-claims.py

# A Rust source under compiler/src/ over the limit is listed in
# SOURCE_SIZE_LIST with the status board item that records its split, so its
# split is recorded work instead of unnoticed growth (AGENTS.md, "Fix or
# record what you notice"). The item may defer the split; it may not be
# missing. Each list line is `<repository path> <board key>`; blank lines and
# `#` lines are ignored. A listed path must be such a tracked source still
# over the limit, so the list stays current: a split file leaves it in the
# change that splits it. Only `compiler/src/*.rs` is checked: the C runtime
# units, such as the completion bridge, and Rust files elsewhere, such as
# compiler/tests/, are not. The limit sits above every checked source except
# the two entailment files, each thousands of lines past it, so it asks for no
# items the evidence does not already call for; lower it once those are split.
SOURCE_LINE_LIMIT ?= 4000
SOURCE_SIZE_LIST ?= .github/oversized-sources.txt
source-size:
	@list='$(SOURCE_SIZE_LIST)'; status=0; checked=0; listed=' '; number=0; \
	test -f "$$list" || { echo "source size: $$list is missing" >&2; exit 1; }; \
	sources="$$(git ls-files -- 'compiler/src/*.rs')" || exit 1; \
	test -n "$$sources" || { echo "source size: no compiler sources found" >&2; exit 1; }; \
	while IFS= read -r line || test -n "$$line"; do \
		number=$$((number + 1)); \
		set -f; set -- $$line; set +f; \
		test "$$#" -gt 0 || continue; \
		case "$$1" in '#'*) continue ;; esac; \
		where="source size: $$list:$$number"; \
		case "$$listed" in *" $$1 "*) echo "$$where: $$1 is listed twice" >&2; status=1; continue ;; esac; \
		listed="$$listed$$1 "; \
		if test "$$#" -ne 2 || ! printf '%s\n' "$$2" | grep -q -x -E '[a-z][a-z0-9]*(-[a-z0-9]+)+'; then \
			echo "$$where: expected '<path> <board key>', got '$$line'" >&2; status=1; continue; \
		fi; \
		if ! printf '%s\n' "$$sources" | grep -q -x -F -e "$$1"; then \
			echo "$$where: $$1 is not a tracked compiler source; remove its line" >&2; status=1; continue; \
		fi; \
		lines="$$(wc -l < "$$1" | tr -d ' ')"; \
		if test "$$lines" -le $(SOURCE_LINE_LIMIT); then \
			echo "$$where: $$1 has $$lines lines, no longer over $(SOURCE_LINE_LIMIT); remove its line and update board item $$2" >&2; status=1; \
		fi; \
	done < "$$list"; \
	perl -e 'my ($$limit, $$listed) = splice @ARGV, 0, 2; my $$bad = 0;' \
		-e 'for my $$file (@ARGV) {' \
		-e '	open my $$fh, "<", $$file or die "$$file: $$!"; local $$/;' \
		-e '	my $$text = <$$fh> // ""; my $$lines = $$text =~ tr/\n//;' \
		-e '	next if $$lines <= $$limit || index($$listed, " $$file ") >= 0;' \
		-e '	warn "source size: $$file has $$lines lines, over $$limit; split it or list it in $(SOURCE_SIZE_LIST) with the status board key\n"; $$bad = 1;' \
		-e '} exit $$bad' $(SOURCE_LINE_LIMIT) "$$listed" $$sources || status=1; \
	set -- $$sources; checked=$$#; \
	test "$$status" -ne 0 || echo "source size: $$checked compiler sources checked; every one over $(SOURCE_LINE_LIMIT) lines is listed in $$list"; \
	exit $$status

spec-append-only-staged:
	@changes="$$(git diff --cached --name-status --diff-filter=MDRCT -- 'spec/kernel-spec-v*.md')" || exit 1; \
	if test -n "$$changes"; then \
		echo "spec append-only violation: released specifications changed:" >&2; \
		echo "$$changes" >&2; \
		exit 1; \
	fi
	@echo "spec append-only: no released kernel specification was modified or removed"

# The specification's own bytes are its identity, and build.rs derives them
# on every build that touches those bytes. Live prose quotes neither a digest
# nor an "active vN" sentence: both went stale at every activation, so this
# negative check keeps them out of the guidance files.
spec-prose-integrity:
	@failed=0; \
	for file in README.md README.zh-CN.md AGENTS.md docs/*.md; do \
		if grep -nE '(^|[^0-9a-f])[0-9a-f]{64}([^0-9a-f]|$$)' "$$file"; then \
			echo "spec prose integrity: $$file quotes a specification digest; the identity is derived from the specification's own bytes" >&2; failed=1; \
		fi; \
	done; \
	for file in README.md README.zh-CN.md AGENTS.md docs/*.md; do \
		if grep -nE 'Kernel specification v[0-9]+\.[0-9]+ is the active|[Aa]ctive language authority(:| is) v[0-9]+\.[0-9]+|active v[0-9]+\.[0-9]+ (guidance|authority)|the exact v[0-9]+\.[0-9]+ bytes' "$$file"; then \
			echo "spec prose integrity: $$file names a version as the active authority; say 'the active specification at spec/kernel-spec.md' instead" >&2; failed=1; \
		fi; \
	done; \
	test "$$failed" -eq 0 || exit 1; \
	echo "spec prose integrity: live prose quotes no specification digest and names no version as the active authority"

conformance:
	$(call self_test,cd tests/conformance && $(PY) test_runner.py)
	$(PY) tests/conformance/runner.py coverage

compiler:
	$(MAKE) -C compiler check

# Test the separate paired runner's result integrity with synthetic data only.
# No compiler, native image or timing campaign is part of this gate stage.
performance-instrument:
	@$(call self_test,sh tests/performance/test-verdict.sh)

# Reproduce the self-tests of completed research instruments when revisiting
# their dated results. This is deliberately outside the active compiler gate.
# research-boundary: manual-only
historical-tool-tests:
	@$(CHECK_RUN) historical-tool-tests $(MAKE) --no-print-directory _historical-tool-tests

# research-boundary: manual-only
_historical-tool-tests:
	@mkdir -p "$(RESEARCH_TEST_TMP)/frequency" "$(RESEARCH_CARGO_TARGET)"
	TMPDIR="$(RESEARCH_TEST_TMP)/frequency" $(MAKE) -C research/experiments/frequency-study check PYTHON=python3 CARGO_TARGET_DIR="$(RESEARCH_CARGO_TARGET)/frequency"
	cd research/experiments/default-floor && TMPDIR="$(RESEARCH_TEST_TMP)" $(PY) -m unittest discover -s tests -p 'test_*.py' -v
	TMPDIR="$(RESEARCH_TEST_TMP)" CARGO_TARGET_DIR="$(RESEARCH_CARGO_TARGET)/utf8-baseline" cargo test --locked --offline --manifest-path research/experiments/default-floor/utf8parse/rust-baseline/Cargo.toml
	TMPDIR="$(RESEARCH_TEST_TMP)" CARGO_TARGET_DIR="$(RESEARCH_CARGO_TARGET)/utf8-harness" cargo test --locked --offline --manifest-path research/experiments/default-floor/utf8parse/harness/Cargo.toml
	TMPDIR="$(RESEARCH_TEST_TMP)" CARGO_TARGET_DIR="$(RESEARCH_CARGO_TARGET)/percent-baseline" cargo test --locked --offline --manifest-path research/experiments/default-floor/percent-decode/rust-baseline/Cargo.toml
	TMPDIR="$(RESEARCH_TEST_TMP)" CARGO_TARGET_DIR="$(RESEARCH_CARGO_TARGET)/percent-harness" cargo test --locked --offline --manifest-path research/experiments/default-floor/percent-decode/harness/Cargo.toml

# Focused conformance invocation. The full gate already reaches this ordinary
# test through the shared corpus executable and must not run it twice.
conformance-run:
	$(NO_CORE_DUMPS) cd compiler && $(CHECK_RUN) conformance-run cargo test --profile gate --test corpus --locked --offline -- conformance::adapter:: --nocapture

# one-time: point git at the tracked hooks (pre-commit and pre-merge-commit)
install-hooks:
	git config core.hooksPath governance/hooks
	@echo "installed governance/hooks (pre-commit, pre-merge-commit)"

.PHONY: historical-tool-tests _historical-tool-tests check _check check-groups check-parts check-group static repository-invariants test-fast-state test-change-scope spec-archives spec-form reference-table readme-translation guidance safety-claims source-size spec-append-only-staged spec-prose-integrity design-lint design-log-archived design-ready conformance compiler performance-instrument conformance-run install-hooks
