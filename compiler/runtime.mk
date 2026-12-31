# Reuse production runtime objects for formal native callers and experiments.
# Consumers supply ROOT, BUILD and CLANG. Retire this include when the compiler
# provides a reusable linked-library artifact for these callers.
NATIVE_ROOT := $(ROOT)/compiler/src/backend
NATIVE_INVENTORY := $(ROOT)/compiler/runtime-units.mk
NATIVE_BUILD_RULES := $(lastword $(MAKEFILE_LIST)) $(NATIVE_INVENTORY)
include $(NATIVE_INVENTORY)
runtime_paths = $(foreach unit,$(1),$(word 2,$(subst :, ,$(unit))))
ifeq ($(OS),Windows_NT)
NATIVE_PLATFORM := windows
NATIVE_COMPILE_FLAGS :=
NATIVE_LINK_FLAGS := -lws2_32 -lshell32
else
NATIVE_PLATFORM := posix
NATIVE_COMPILE_FLAGS := -pthread
NATIVE_LINK_FLAGS := -pthread -lm
endif
NATIVE_FILES := $(sort $(filter %:all:compile %:$(NATIVE_PLATFORM):compile,$(RUNTIME_UNITS)))
NATIVE_C := $(filter %.c,$(call runtime_paths,$(NATIVE_FILES)))
NATIVE_IR := $(filter %.ll,$(call runtime_paths,$(NATIVE_FILES)))
NATIVE_HEAP := $(call runtime_paths,$(filter %:all:heap,$(RUNTIME_UNITS)))
NATIVE_INCLUDED := $(call runtime_paths,$(filter %:all:stage,$(RUNTIME_UNITS)))
# The HOST_OPTIMIZATION_ARGUMENTS (src/backend/runtime.rs), which every
# runtime unit compiles with; keep the two equal. The driver also gives each C
# unit the stack-probe arguments of its host (whitefoot::runtime_stack_probe_arguments,
# chosen at run time from the target and the clang's capability probe); this
# instrument leaves them out, because both sides of a timing comparison link
# the same objects and the probes change only the prologue of a frame over a
# page, which one I/O function has.
NATIVE_OPTIMIZATION_FLAGS := -O2 -falign-functions=64
NATIVE_HEADERS := $(addprefix $(NATIVE_ROOT)/,$(filter %.h,$(NATIVE_INCLUDED)))
# The allocator member is extracted only for callers with emitted heap code.
# Listing it as a plain object would impose malloc/free on heap-free callers.
NATIVE_OBJECTS := $(addprefix $(BUILD)/native/,$(NATIVE_C:.c=.o) $(NATIVE_IR:.ll=_ir.o) $(NATIVE_HEAP:.c=.a))
.SECONDARY: $(NATIVE_OBJECTS)
# The keyed tables' unit compiles the map's source in.
$(BUILD)/native/keyed_table.o: $(addprefix $(NATIVE_ROOT)/,$(filter %.c,$(NATIVE_INCLUDED)))
NATIVE_CONFIG := $(BUILD)/native/configuration.txt
NATIVE_CALLER_DEFAULT := $(.DEFAULT_GOAL)

.PHONY: native-configuration-force
native-configuration-force:

# A shared scratch directory may outlive a checkout or compiler/flag change.
# Compare construction identity, not a cached assertion verdict.
$(NATIVE_CONFIG): native-configuration-force
	@mkdir -p $(dir $@)
	@{ printf '%s\n' "$(NATIVE_ROOT)" "$(CLANG)" "$(NATIVE_OPTIMIZATION_FLAGS)" "$(NATIVE_COMPILE_FLAGS)" "$(NATIVE_LINK_FLAGS)"; $(CLANG) --version; } > $@.new
	@cmp -s $@.new $@ || mv -f $@.new $@
	@rm -f $@.new

$(BUILD)/native/%.o: $(NATIVE_ROOT)/%.c $(NATIVE_HEADERS) $(NATIVE_CONFIG) $(NATIVE_BUILD_RULES)
	mkdir -p $(dir $@)
	$(CLANG) -std=c11 $(NATIVE_OPTIMIZATION_FLAGS) $(NATIVE_COMPILE_FLAGS) -I$(NATIVE_ROOT) -I$(NATIVE_ROOT)/completion -c $< -o $@

$(BUILD)/native/%_ir.o: $(NATIVE_ROOT)/%.ll $(NATIVE_CONFIG) $(NATIVE_BUILD_RULES)
	mkdir -p $(dir $@)
	$(CLANG) $(NATIVE_OPTIMIZATION_FLAGS) -Wno-override-module -x ir -c $< -o $@

$(BUILD)/native/heap.a: $(BUILD)/native/heap.o
	$(AR) rcs $@ $<

# This include supplies construction rules, not its caller's default command.
.DEFAULT_GOAL := $(NATIVE_CALLER_DEFAULT)
