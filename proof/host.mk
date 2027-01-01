include Makefile

# Native host operations for the Lean interpreter, with the same POSIX
# runtime units as the compiler. The interpreter calls the C bodies directly.
.PHONY: lean-host
lean-host: $(COMPLETION_TMP)/lean-host
$(COMPLETION_TMP)/lean-host: ../proof/host.c $(filter %.c,$(call runtime_sources,posix)) $(COMPLETION_HEADERS) runtime-units.mk Makefile ../proof/host.mk
	@mkdir -p "$(@D)"
	$(CC) -std=c11 -O2 -pthread -Wall -Wextra -Werror -Isrc/backend $(filter-out %/completion/bridge.c,$(filter %.c,$^)) -o "$@"
