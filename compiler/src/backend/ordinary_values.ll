; Ordinary linked definitions with the exact Whitefoot FunctionAbi.
; Every host function's link name is its standard library identity,
; wf_std.<module>.<name> [MOD-10], which no C identifier can spell, so each
; is defined here over its C body wf__body_<name>. A range reference crosses
; the call as its element pointer and count, as every WF call passes it; the
; C bodies of those functions take a pointer to one view, since C aggregate
; parameter coercions differ between target ABIs. A narrow integer is passed
; zero-extended, as a C callee may assume on every supported target.
; A result whose scalar leaves fit the return registers crosses as its LLVM
; first-class value, one register per leaf; its C body writes the ordinary
; representation through a pointer, since C packs small struct returns
; differently on each target.
; This file is library implementation, with no compiler operation dispatch.
; Every definition starts on a 64-byte boundary, as the emitter's do and as
; -falign-functions=64 makes the C runtime's, which that option cannot do
; for LLVM input (design/compiler/code-alignment.md).
; A waiting host function [WAIT-1] is defined as two entries, `.start` and
; `.finish`, each with the function's own parameters and then the running
; context's operation block: the start submits the operation into that block
; or answers at once, returning 0 when it wrote the result, 1 when its
; operation has already completed, 2 when it is still pending, or 3 when
; shared-unit acquisition must be retried after each wake. The finish reads
; the completed record or updates and releases the acquired shared unit. The waiting function that calls them
; suspends between the two (design/compiler/waiting-contexts.md).

declare void @wf__body_host_copy_bytes(ptr, ptr, ptr, i64, i64)

define void @wf_std.text.host_copy_bytes(ptr %result, ptr %value, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_host_copy_bytes(ptr %result, ptr %value, ptr %view, i64 %start, i64 %end)
  ret void
}

declare void @wf__body_host_copy_name_bytes(ptr, ptr, ptr, i64, i64)

define void @wf_std.text.host_copy_name_bytes(ptr %result, ptr %value, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_host_copy_name_bytes(ptr %result, ptr %value, ptr %view, i64 %start, i64 %end)
  ret void
}

declare void @wf__body_error_copy_description(ptr, ptr, ptr, i64, i64)

define void @wf_std.io.error_copy_description(ptr %result, ptr %error, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_error_copy_description(ptr %result, ptr %error, ptr %view, i64 %start, i64 %end)
  ret void
}

declare void @wf__body_error_copy_class_description(ptr, ptr, ptr, i64, i64)

define void @wf_std.io.error_copy_class_description(ptr %result, ptr %error, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_error_copy_class_description(ptr %result, ptr %error, ptr %view, i64 %start, i64 %end)
  ret void
}

declare void @wf__body_host_copy_utf8(ptr, ptr, ptr, i64, i64)

define void @wf_std.text.host_copy_utf8(ptr %result, ptr %value, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_host_copy_utf8(ptr %result, ptr %value, ptr %view, i64 %start, i64 %end)
  ret void
}

declare i32 @wf__body_read_at_start(ptr, ptr, ptr, ptr, i64, i64, i64, ptr)

define i32 @wf_std.fs.read_at.start(ptr %result, ptr %factory, ptr %file, ptr %destination.data, i64 %destination.len, i64 %offset, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  %state = call i32 @wf__body_read_at_start(ptr %result, ptr %factory, ptr %file, ptr %view, i64 %offset, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_read_at_finish(ptr, ptr, ptr, ptr, i64, i64, i64, ptr)

define void @wf_std.fs.read_at.finish(ptr %result, ptr %factory, ptr %file, ptr %destination.data, i64 %destination.len, i64 %offset, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_read_at_finish(ptr %result, ptr %factory, ptr %file, ptr %view, i64 %offset, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_write_once_start(ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define i32 @wf_std.io.write_once.start(ptr %result, ptr %factory, ptr %output, ptr %source.data, i64 %source.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %source.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %source.len, ptr %view.len, align 8
  %state = call i32 @wf__body_write_once_start(ptr %result, ptr %factory, ptr %output, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_write_once_finish(ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define void @wf_std.io.write_once.finish(ptr %result, ptr %factory, ptr %output, ptr %source.data, i64 %source.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %source.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %source.len, ptr %view.len, align 8
  call void @wf__body_write_once_finish(ptr %result, ptr %factory, ptr %output, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i32 @wf__body_open_directory_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.open_directory.start(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  %state = call i32 @wf__body_open_directory_start(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_directory_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.open_directory.finish(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  call void @wf__body_open_directory_finish(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_open_directory_write_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.open_directory_write.start(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  %state = call i32 @wf__body_open_directory_write_start(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_directory_write_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.open_directory_write.finish(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  call void @wf__body_open_directory_write_finish(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_directory_next_start(ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.directory_next.start(ptr %result, ptr %source, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  %state = call i32 @wf__body_directory_next_start(ptr %result, ptr %source, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_directory_next_finish(ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.directory_next.finish(ptr %result, ptr %source, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_directory_next_finish(ptr %result, ptr %source, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_open_file_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.open_file.start(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  %state = call i32 @wf__body_open_file_start(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_file_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.open_file.finish(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  call void @wf__body_open_file_finish(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_read_next_start(ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define i32 @wf_std.io.read_next.start(ptr %result, ptr %factory, ptr %input, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  %state = call i32 @wf__body_read_next_start(ptr %result, ptr %factory, ptr %input, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_read_next_finish(ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define void @wf_std.io.read_next.finish(ptr %result, ptr %factory, ptr %input, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_read_next_finish(ptr %result, ptr %factory, ptr %input, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i32 @wf__body_receive_next_start(ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define i32 @wf_std.net.receive_next.start(ptr %result, ptr %receive, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  %state = call i32 @wf__body_receive_next_start(ptr %result, ptr %receive, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_receive_next_finish(ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define void @wf_std.net.receive_next.finish(ptr %result, ptr %receive, ptr %destination.data, i64 %destination.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %destination.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %destination.len, ptr %view.len, align 8
  call void @wf__body_receive_next_finish(ptr %result, ptr %receive, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i32 @wf__body_send_once_start(ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define i32 @wf_std.net.send_once.start(ptr %result, ptr %send, ptr %source.data, i64 %source.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %source.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %source.len, ptr %view.len, align 8
  %state = call i32 @wf__body_send_once_start(ptr %result, ptr %send, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_send_once_finish(ptr, ptr, ptr, i64, i64, ptr, ptr, ptr)

define void @wf_std.net.send_once.finish(ptr %result, ptr %send, ptr %source.data, i64 %source.len, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %source.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %source.len, ptr %view.len, align 8
  call void @wf__body_send_once_finish(ptr %result, ptr %send, ptr %view, i64 %start, i64 %end, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i64 @wf__body_args_count(ptr)

define i64 @wf_std.text.args_count(ptr %args) align 64 {
entry:
  %count = tail call i64 @wf__body_args_count(ptr %args)
  ret i64 %count
}

declare void @wf__body_arg_get(ptr, ptr, i64)

define void @wf_std.text.arg_get(ptr %result, ptr %args, i64 %position) align 64 {
entry:
  tail call void @wf__body_arg_get(ptr %result, ptr %args, i64 %position)
  ret void
}

declare i64 @wf__body_host_bytes_len(ptr)

define i64 @wf_std.text.host_bytes_len(ptr %value) align 64 {
entry:
  %length = tail call i64 @wf__body_host_bytes_len(ptr %value)
  ret i64 %length
}

declare void @wf__body_host_utf8_len(ptr, ptr)

; `Result<u64, Utf8Error>` is `{ i8, i64, i1 }`: the tag, the `Ok` value and
; the one-bit `Utf8Invalid` tag, which the C body stores as a byte.
define { i8, i64, i1 } @wf_std.text.host_utf8_len(ptr %value) align 64 {
entry:
  %result = alloca { i8, i64, i8 }, align 8
  call void @wf__body_host_utf8_len(ptr %result, ptr %value)
  %tag = load i8, ptr %result, align 8
  %ok.field = getelementptr inbounds { i8, i64, i8 }, ptr %result, i32 0, i32 1
  %ok = load i64, ptr %ok.field, align 8
  %error.field = getelementptr inbounds { i8, i64, i8 }, ptr %result, i32 0, i32 2
  %error.byte = load i8, ptr %error.field, align 8
  %error = trunc i8 %error.byte to i1
  %with.tag = insertvalue { i8, i64, i1 } poison, i8 %tag, 0
  %with.ok = insertvalue { i8, i64, i1 } %with.tag, i64 %ok, 1
  %returned = insertvalue { i8, i64, i1 } %with.ok, i1 %error, 2
  ret { i8, i64, i1 } %returned
}

declare void @wf__body_relative_path(ptr, ptr)

define void @wf_std.fs.relative_path(ptr %result, ptr %value) align 64 {
entry:
  tail call void @wf__body_relative_path(ptr %result, ptr %value)
  ret void
}

declare void @wf__body_factory_share(ptr, ptr)

define void @wf_std.io.factory_share(ptr %result, ptr %factory) align 64 {
entry:
  tail call void @wf__body_factory_share(ptr %result, ptr %factory)
  ret void
}

declare i32 @wf__body_open_read_start(ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.open_read.start(ptr %result, ptr %factory, ptr %root, ptr %path, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_open_read_start(ptr %result, ptr %factory, ptr %root, ptr %path, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_read_finish(ptr, ptr, ptr, ptr, ptr)

define void @wf_std.fs.open_read.finish(ptr %result, ptr %factory, ptr %root, ptr %path, ptr %operation) align 64 {
entry:
  call void @wf__body_open_read_finish(ptr %result, ptr %factory, ptr %root, ptr %path, ptr %operation)
  ret void
}

; The host-path opens [PRE-2]: a `PathEncoding` crosses as its one-bit tag,
; which its C body takes zero-extended.
declare i32 @wf__body_open_host_read_start(ptr, ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.open_host_read.start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_open_host_read_start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_host_read_finish(ptr, ptr, ptr, ptr, ptr, ptr)

define void @wf_std.fs.open_host_read.finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation) align 64 {
entry:
  call void @wf__body_open_host_read_finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation)
  ret void
}

declare i32 @wf__body_open_host_read_bytes_start(ptr, ptr, ptr, ptr, ptr, i64, i64, i8 zeroext, ptr)

define i32 @wf_std.fs.open_host_read_bytes.start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path.data, i64 %path.len, i64 %start, i64 %end, i1 %encoding, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %path.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %path.len, ptr %view.len, align 8
  %encoding.tag = zext i1 %encoding to i8
  %state = call i32 @wf__body_open_host_read_bytes_start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %view, i64 %start, i64 %end, i8 zeroext %encoding.tag, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_host_read_bytes_finish(ptr, ptr, ptr, ptr, ptr, i64, i64, i8 zeroext, ptr)

define void @wf_std.fs.open_host_read_bytes.finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path.data, i64 %path.len, i64 %start, i64 %end, i1 %encoding, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %path.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %path.len, ptr %view.len, align 8
  %encoding.tag = zext i1 %encoding to i8
  call void @wf__body_open_host_read_bytes_finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %view, i64 %start, i64 %end, i8 zeroext %encoding.tag, ptr %operation)
  ret void
}

declare i32 @wf__body_open_host_directory_read_start(ptr, ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.open_host_directory_read.start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_open_host_directory_read_start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_host_directory_read_finish(ptr, ptr, ptr, ptr, ptr, ptr)

define void @wf_std.fs.open_host_directory_read.finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation) align 64 {
entry:
  call void @wf__body_open_host_directory_read_finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation)
  ret void
}

declare i32 @wf__body_open_host_directory_read_bytes_start(ptr, ptr, ptr, ptr, ptr, i64, i64, i8 zeroext, ptr)

define i32 @wf_std.fs.open_host_directory_read_bytes.start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path.data, i64 %path.len, i64 %start, i64 %end, i1 %encoding, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %path.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %path.len, ptr %view.len, align 8
  %encoding.tag = zext i1 %encoding to i8
  %state = call i32 @wf__body_open_host_directory_read_bytes_start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %view, i64 %start, i64 %end, i8 zeroext %encoding.tag, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_host_directory_read_bytes_finish(ptr, ptr, ptr, ptr, ptr, i64, i64, i8 zeroext, ptr)

define void @wf_std.fs.open_host_directory_read_bytes.finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path.data, i64 %path.len, i64 %start, i64 %end, i1 %encoding, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %path.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %path.len, ptr %view.len, align 8
  %encoding.tag = zext i1 %encoding to i8
  call void @wf__body_open_host_directory_read_bytes_finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %view, i64 %start, i64 %end, i8 zeroext %encoding.tag, ptr %operation)
  ret void
}

declare i32 @wf__body_open_host_directory_start(ptr, ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.open_host_directory.start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_open_host_directory_start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_host_directory_finish(ptr, ptr, ptr, ptr, ptr, ptr)

define void @wf_std.fs.open_host_directory.finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation) align 64 {
entry:
  call void @wf__body_open_host_directory_finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path, ptr %operation)
  ret void
}

declare i32 @wf__body_open_host_directory_bytes_start(ptr, ptr, ptr, ptr, ptr, i64, i64, i8 zeroext, ptr)

define i32 @wf_std.fs.open_host_directory_bytes.start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path.data, i64 %path.len, i64 %start, i64 %end, i1 %encoding, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %path.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %path.len, ptr %view.len, align 8
  %encoding.tag = zext i1 %encoding to i8
  %state = call i32 @wf__body_open_host_directory_bytes_start(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %view, i64 %start, i64 %end, i8 zeroext %encoding.tag, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_host_directory_bytes_finish(ptr, ptr, ptr, ptr, ptr, i64, i64, i8 zeroext, ptr)

define void @wf_std.fs.open_host_directory_bytes.finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %path.data, i64 %path.len, i64 %start, i64 %end, i1 %encoding, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %path.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %path.len, ptr %view.len, align 8
  %encoding.tag = zext i1 %encoding to i8
  call void @wf__body_open_host_directory_bytes_finish(ptr %result, ptr %factory, ptr %paths, ptr %base, ptr %view, i64 %start, i64 %end, i8 zeroext %encoding.tag, ptr %operation)
  ret void
}

declare i32 @wf__body_open_directory_source_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.open_directory_source.start(ptr %result, ptr %factory, ptr %directory, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_open_directory_source_start(ptr %result, ptr %factory, ptr %directory, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_directory_source_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.open_directory_source.finish(ptr %result, ptr %factory, ptr %directory, ptr %operation) align 64 {
entry:
  call void @wf__body_open_directory_source_finish(ptr %result, ptr %factory, ptr %directory, ptr %operation)
  ret void
}

declare i32 @wf__body_close_read_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.close_read.start(ptr %result, ptr %factory, ptr %file, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_read_start(ptr %result, ptr %factory, ptr %file, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_read_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.close_read.finish(ptr %result, ptr %factory, ptr %file, ptr %operation) align 64 {
entry:
  call void @wf__body_close_read_finish(ptr %result, ptr %factory, ptr %file, ptr %operation)
  ret void
}

declare i32 @wf__body_close_directory_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.close_directory.start(ptr %result, ptr %factory, ptr %directory, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_directory_start(ptr %result, ptr %factory, ptr %directory, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_directory_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.close_directory.finish(ptr %result, ptr %factory, ptr %directory, ptr %operation) align 64 {
entry:
  call void @wf__body_close_directory_finish(ptr %result, ptr %factory, ptr %directory, ptr %operation)
  ret void
}

declare i32 @wf__body_close_directory_source_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.close_directory_source.start(ptr %result, ptr %factory, ptr %source, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_directory_source_start(ptr %result, ptr %factory, ptr %source, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_directory_source_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.close_directory_source.finish(ptr %result, ptr %factory, ptr %source, ptr %operation) align 64 {
entry:
  call void @wf__body_close_directory_source_finish(ptr %result, ptr %factory, ptr %source, ptr %operation)
  ret void
}

declare void @wf__body_socket_address_v4(ptr, i8 zeroext, i8 zeroext, i8 zeroext, i8 zeroext, i16 zeroext)

define void @wf_std.net.socket_address_v4(ptr %result, i8 %a, i8 %b, i8 %c, i8 %d, i16 %port) align 64 {
entry:
  tail call void @wf__body_socket_address_v4(ptr %result, i8 zeroext %a, i8 zeroext %b, i8 zeroext %c, i8 zeroext %d, i16 zeroext %port)
  ret void
}

declare void @wf__body_socket_address_v6(ptr, i16 zeroext, i16 zeroext, i16 zeroext, i16 zeroext, i16 zeroext, i16 zeroext, i16 zeroext, i16 zeroext, i16 zeroext)

define void @wf_std.net.socket_address_v6(ptr %result, i16 %a, i16 %b, i16 %c, i16 %d, i16 %e, i16 %f, i16 %g, i16 %h, i16 %port) align 64 {
entry:
  tail call void @wf__body_socket_address_v6(ptr %result, i16 zeroext %a, i16 zeroext %b, i16 zeroext %c, i16 zeroext %d, i16 zeroext %e, i16 zeroext %f, i16 zeroext %g, i16 zeroext %h, i16 zeroext %port)
  ret void
}

declare void @wf__body_socket_address_ip(ptr, ptr)

; `IpAddress` is a union-laid-out enum, which is memory-only and returns
; through its destination (design/compiler/payload-enum-layout.md).
define void @wf_std.net.socket_address_ip(ptr %result, ptr %address) align 64 {
entry:
  tail call void @wf__body_socket_address_ip(ptr %result, ptr %address)
  ret void
}

declare zeroext i16 @wf__body_socket_address_port(ptr)

define i16 @wf_std.net.socket_address_port(ptr %address) align 64 {
entry:
  %port = tail call zeroext i16 @wf__body_socket_address_port(ptr %address)
  ret i16 %port
}

declare void @wf__body_local_address(ptr, ptr)

define void @wf_std.net.local_address(ptr %result, ptr %receive) align 64 {
entry:
  tail call void @wf__body_local_address(ptr %result, ptr %receive)
  ret void
}

declare void @wf__body_listener_address(ptr, ptr)

define void @wf_std.net.listener_address(ptr %result, ptr %listener) align 64 {
entry:
  tail call void @wf__body_listener_address(ptr %result, ptr %listener)
  ret void
}

declare i32 @wf__body_tcp_listen_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.net.tcp_listen.start(ptr %result, ptr %factory, ptr %address, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_tcp_listen_start(ptr %result, ptr %factory, ptr %address, ptr %operation)
  ret i32 %state
}

declare void @wf__body_tcp_listen_finish(ptr, ptr, ptr, ptr)

define void @wf_std.net.tcp_listen.finish(ptr %result, ptr %factory, ptr %address, ptr %operation) align 64 {
entry:
  call void @wf__body_tcp_listen_finish(ptr %result, ptr %factory, ptr %address, ptr %operation)
  ret void
}

declare i32 @wf__body_tcp_accept_start(ptr, ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.net.tcp_accept.start(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_tcp_accept_start(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_tcp_accept_finish(ptr, ptr, ptr, ptr, ptr, ptr)

define void @wf_std.net.tcp_accept.finish(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  call void @wf__body_tcp_accept_finish(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i32 @wf__body_tcp_connect_start(ptr, ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.net.tcp_connect.start(ptr %result, ptr %factory, ptr %address, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_tcp_connect_start(ptr %result, ptr %factory, ptr %address, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_tcp_connect_finish(ptr, ptr, ptr, ptr, ptr, ptr)

define void @wf_std.net.tcp_connect.finish(ptr %result, ptr %factory, ptr %address, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  call void @wf__body_tcp_connect_finish(ptr %result, ptr %factory, ptr %address, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i32 @wf__body_close_listener_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.net.close_listener.start(ptr %result, ptr %factory, ptr %listener, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_listener_start(ptr %result, ptr %factory, ptr %listener, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_listener_finish(ptr, ptr, ptr, ptr)

define void @wf_std.net.close_listener.finish(ptr %result, ptr %factory, ptr %listener, ptr %operation) align 64 {
entry:
  call void @wf__body_close_listener_finish(ptr %result, ptr %factory, ptr %listener, ptr %operation)
  ret void
}

declare i32 @wf__body_close_receive_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.net.close_receive.start(ptr %result, ptr %factory, ptr %receive, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_receive_start(ptr %result, ptr %factory, ptr %receive, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_receive_finish(ptr, ptr, ptr, ptr)

define void @wf_std.net.close_receive.finish(ptr %result, ptr %factory, ptr %receive, ptr %operation) align 64 {
entry:
  call void @wf__body_close_receive_finish(ptr %result, ptr %factory, ptr %receive, ptr %operation)
  ret void
}

declare i32 @wf__body_close_send_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.net.close_send.start(ptr %result, ptr %factory, ptr %send, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_send_start(ptr %result, ptr %factory, ptr %send, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_send_finish(ptr, ptr, ptr, ptr)

define void @wf_std.net.close_send.finish(ptr %result, ptr %factory, ptr %send, ptr %operation) align 64 {
entry:
  call void @wf__body_close_send_finish(ptr %result, ptr %factory, ptr %send, ptr %operation)
  ret void
}

declare i32 @wf__body_open_append_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.open_append.start(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  %state = call i32 @wf__body_open_append_start(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_open_append_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.open_append.finish(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  call void @wf__body_open_append_finish(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_create_new_file_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.create_new_file.start(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  %state = call i32 @wf__body_create_new_file_start(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_create_new_file_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.create_new_file.finish(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  call void @wf__body_create_new_file_finish(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_append_once_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.append_once.start(ptr %result, ptr %factory, ptr %file, ptr %source.data, i64 %source.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %source.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %source.len, ptr %view.len, align 8
  %state = call i32 @wf__body_append_once_start(ptr %result, ptr %factory, ptr %file, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_append_once_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.append_once.finish(ptr %result, ptr %factory, ptr %file, ptr %source.data, i64 %source.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %source.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %source.len, ptr %view.len, align 8
  call void @wf__body_append_once_finish(ptr %result, ptr %factory, ptr %file, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_sync_file_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.sync_file.start(ptr %result, ptr %factory, ptr %file, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_sync_file_start(ptr %result, ptr %factory, ptr %file, ptr %operation)
  ret i32 %state
}

declare void @wf__body_sync_file_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.sync_file.finish(ptr %result, ptr %factory, ptr %file, ptr %operation) align 64 {
entry:
  call void @wf__body_sync_file_finish(ptr %result, ptr %factory, ptr %file, ptr %operation)
  ret void
}

declare i32 @wf__body_truncate_file_start(ptr, ptr, ptr, i64, ptr)

define i32 @wf_std.fs.truncate_file.start(ptr %result, ptr %factory, ptr %file, i64 %length, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_truncate_file_start(ptr %result, ptr %factory, ptr %file, i64 %length, ptr %operation)
  ret i32 %state
}

declare void @wf__body_truncate_file_finish(ptr, ptr, ptr, i64, ptr)

define void @wf_std.fs.truncate_file.finish(ptr %result, ptr %factory, ptr %file, i64 %length, ptr %operation) align 64 {
entry:
  call void @wf__body_truncate_file_finish(ptr %result, ptr %factory, ptr %file, i64 %length, ptr %operation)
  ret void
}

declare i32 @wf__body_close_write_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.close_write.start(ptr %result, ptr %factory, ptr %file, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_write_start(ptr %result, ptr %factory, ptr %file, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_write_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.close_write.finish(ptr %result, ptr %factory, ptr %file, ptr %operation) align 64 {
entry:
  call void @wf__body_close_write_finish(ptr %result, ptr %factory, ptr %file, ptr %operation)
  ret void
}

declare i32 @wf__body_close_directory_write_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.close_directory_write.start(ptr %result, ptr %factory, ptr %directory, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_directory_write_start(ptr %result, ptr %factory, ptr %directory, ptr %operation)
  ret i32 %state
}

declare void @wf__body_close_directory_write_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.close_directory_write.finish(ptr %result, ptr %factory, ptr %directory, ptr %operation) align 64 {
entry:
  call void @wf__body_close_directory_write_finish(ptr %result, ptr %factory, ptr %directory, ptr %operation)
  ret void
}

declare i32 @wf__body_sleep_until_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.time.sleep_until.start(ptr %result, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_sleep_until_start(ptr %result, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

declare void @wf__body_sleep_until_finish(ptr, ptr, ptr, ptr)

define void @wf_std.time.sleep_until.finish(ptr %result, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  call void @wf__body_sleep_until_finish(ptr %result, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare void @wf__body_clock_share(ptr, ptr)

define void @wf_std.time.clock_share(ptr %result, ptr %clock) align 64 {
entry:
  call void @wf__body_clock_share(ptr %result, ptr %clock)
  ret void
}

declare void @wf__body_wall_clock_share(ptr, ptr)

define void @wf_std.time.wall_clock_share(ptr %result, ptr %clock) align 64 {
entry:
  call void @wf__body_wall_clock_share(ptr %result, ptr %clock)
  ret void
}

declare void @wf__body_now(ptr, ptr)

define { i64 } @wf_std.time.now(ptr %clock) align 64 {
entry:
  %result = alloca { i64 }, align 8
  call void @wf__body_now(ptr %result, ptr %clock)
  %value = load { i64 }, ptr %result
  ret { i64 } %value
}

declare void @wf__body_instant_after(ptr, ptr, i64)

define { i64 } @wf_std.time.instant_after(ptr %instant, i64 %nanoseconds) align 64 {
entry:
  %result = alloca { i64 }, align 8
  call void @wf__body_instant_after(ptr %result, ptr %instant, i64 %nanoseconds)
  %value = load { i64 }, ptr %result
  ret { i64 } %value
}

declare i64 @wf__body_nanoseconds_from(ptr, ptr)

define i64 @wf_std.time.nanoseconds_from(ptr %earlier, ptr %later) align 64 {
entry:
  %value = call i64 @wf__body_nanoseconds_from(ptr %earlier, ptr %later)
  ret i64 %value
}

declare zeroext i1 @wf__body_instant_reached(ptr, ptr)

define i1 @wf_std.time.instant_reached(ptr %deadline, ptr %instant) align 64 {
entry:
  %value = call zeroext i1 @wf__body_instant_reached(ptr %deadline, ptr %instant)
  ret i1 %value
}

declare i64 @wf__body_unix_nanoseconds(ptr)

define i64 @wf_std.time.unix_nanoseconds(ptr %clock) align 64 {
entry:
  %value = call i64 @wf__body_unix_nanoseconds(ptr %clock)
  ret i64 %value
}

declare void @wf__body_local_offset_seconds(ptr, ptr, i64)

define { i8, i64 } @wf_std.time.local_offset_seconds(ptr %clock, i64 %at) align 64 {
entry:
  %result = alloca { i8, i64 }, align 8
  call void @wf__body_local_offset_seconds(ptr %result, ptr %clock, i64 %at)
  %offset = load { i8, i64 }, ptr %result, align 8
  ret { i8, i64 } %offset
}

declare void @wf__body_exit_status(ptr, i8 zeroext)

define void @wf_std.process.exit_status(ptr %result, i8 %code) align 64 {
entry:
  tail call void @wf__body_exit_status(ptr %result, i8 zeroext %code)
  ret void
}

; The coroutine entries the context driver calls on a waiting function's
; frame. Only emitted code can name LLVM's coroutine intrinsics, so the driver
; reaches them through these.
declare void @llvm.coro.resume(ptr)
declare void @llvm.coro.destroy(ptr)
declare i1 @llvm.coro.done(ptr)

define void @wf__coro_resume(ptr %frame) align 64 {
entry:
  call void @llvm.coro.resume(ptr %frame)
  ret void
}

define void @wf__coro_destroy(ptr %frame) align 64 {
entry:
  call void @llvm.coro.destroy(ptr %frame)
  ret void
}

define i32 @wf__coro_done(ptr %frame) align 64 {
entry:
  %done = call i1 @llvm.coro.done(ptr %frame)
  %answer = zext i1 %done to i32
  ret i32 %answer
}

declare i32 @wf__body_rename_file_start(ptr, ptr, ptr, ptr, i64, i64, ptr, i64, i64, ptr)

define i32 @wf_std.fs.rename_file.start(ptr %result, ptr %factory, ptr %root, ptr %from.data, i64 %from.len, i64 %from_start, i64 %from_end, ptr %to.data, i64 %to.len, i64 %to_start, i64 %to_end, ptr %operation) align 64 {
entry:
  %from.view = alloca { ptr, i64 }, align 8
  store ptr %from.data, ptr %from.view, align 8
  %from.view.len = getelementptr inbounds { ptr, i64 }, ptr %from.view, i32 0, i32 1
  store i64 %from.len, ptr %from.view.len, align 8
  %to.view = alloca { ptr, i64 }, align 8
  store ptr %to.data, ptr %to.view, align 8
  %to.view.len = getelementptr inbounds { ptr, i64 }, ptr %to.view, i32 0, i32 1
  store i64 %to.len, ptr %to.view.len, align 8
  %state = call i32 @wf__body_rename_file_start(ptr %result, ptr %factory, ptr %root, ptr %from.view, i64 %from_start, i64 %from_end, ptr %to.view, i64 %to_start, i64 %to_end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_rename_file_finish(ptr, ptr, ptr, ptr, i64, i64, ptr, i64, i64, ptr)

define void @wf_std.fs.rename_file.finish(ptr %result, ptr %factory, ptr %root, ptr %from.data, i64 %from.len, i64 %from_start, i64 %from_end, ptr %to.data, i64 %to.len, i64 %to_start, i64 %to_end, ptr %operation) align 64 {
entry:
  %from.view = alloca { ptr, i64 }, align 8
  store ptr %from.data, ptr %from.view, align 8
  %from.view.len = getelementptr inbounds { ptr, i64 }, ptr %from.view, i32 0, i32 1
  store i64 %from.len, ptr %from.view.len, align 8
  %to.view = alloca { ptr, i64 }, align 8
  store ptr %to.data, ptr %to.view, align 8
  %to.view.len = getelementptr inbounds { ptr, i64 }, ptr %to.view, i32 0, i32 1
  store i64 %to.len, ptr %to.view.len, align 8
  call void @wf__body_rename_file_finish(ptr %result, ptr %factory, ptr %root, ptr %from.view, i64 %from_start, i64 %from_end, ptr %to.view, i64 %to_start, i64 %to_end, ptr %operation)
  ret void
}

declare i32 @wf__body_move_file_start(ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.move_file.start(ptr %result, ptr %factory, ptr %from_root, ptr %from.data, i64 %from.len, i64 %from_start, i64 %from_end, ptr %to_root, ptr %to.data, i64 %to.len, i64 %to_start, i64 %to_end, ptr %operation) align 64 {
entry:
  %from.view = alloca { ptr, i64 }, align 8
  store ptr %from.data, ptr %from.view, align 8
  %from.view.len = getelementptr inbounds { ptr, i64 }, ptr %from.view, i32 0, i32 1
  store i64 %from.len, ptr %from.view.len, align 8
  %to.view = alloca { ptr, i64 }, align 8
  store ptr %to.data, ptr %to.view, align 8
  %to.view.len = getelementptr inbounds { ptr, i64 }, ptr %to.view, i32 0, i32 1
  store i64 %to.len, ptr %to.view.len, align 8
  %state = call i32 @wf__body_move_file_start(ptr %result, ptr %factory, ptr %from_root, ptr %from.view, i64 %from_start, i64 %from_end, ptr %to_root, ptr %to.view, i64 %to_start, i64 %to_end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_move_file_finish(ptr, ptr, ptr, ptr, i64, i64, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.move_file.finish(ptr %result, ptr %factory, ptr %from_root, ptr %from.data, i64 %from.len, i64 %from_start, i64 %from_end, ptr %to_root, ptr %to.data, i64 %to.len, i64 %to_start, i64 %to_end, ptr %operation) align 64 {
entry:
  %from.view = alloca { ptr, i64 }, align 8
  store ptr %from.data, ptr %from.view, align 8
  %from.view.len = getelementptr inbounds { ptr, i64 }, ptr %from.view, i32 0, i32 1
  store i64 %from.len, ptr %from.view.len, align 8
  %to.view = alloca { ptr, i64 }, align 8
  store ptr %to.data, ptr %to.view, align 8
  %to.view.len = getelementptr inbounds { ptr, i64 }, ptr %to.view, i32 0, i32 1
  store i64 %to.len, ptr %to.view.len, align 8
  call void @wf__body_move_file_finish(ptr %result, ptr %factory, ptr %from_root, ptr %from.view, i64 %from_start, i64 %from_end, ptr %to_root, ptr %to.view, i64 %to_start, i64 %to_end, ptr %operation)
  ret void
}

declare i32 @wf__body_remove_file_start(ptr, ptr, ptr, ptr, i64, i64, ptr)

define i32 @wf_std.fs.remove_file.start(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  %state = call i32 @wf__body_remove_file_start(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret i32 %state
}

declare void @wf__body_remove_file_finish(ptr, ptr, ptr, ptr, i64, i64, ptr)

define void @wf_std.fs.remove_file.finish(ptr %result, ptr %factory, ptr %root, ptr %name.data, i64 %name.len, i64 %start, i64 %end, ptr %operation) align 64 {
entry:
  %view = alloca { ptr, i64 }, align 8
  store ptr %name.data, ptr %view, align 8
  %view.len = getelementptr inbounds { ptr, i64 }, ptr %view, i32 0, i32 1
  store i64 %name.len, ptr %view.len, align 8
  call void @wf__body_remove_file_finish(ptr %result, ptr %factory, ptr %root, ptr %view, i64 %start, i64 %end, ptr %operation)
  ret void
}

declare i32 @wf__body_sync_directory_start(ptr, ptr, ptr, ptr)

define i32 @wf_std.fs.sync_directory.start(ptr %result, ptr %factory, ptr %root, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_sync_directory_start(ptr %result, ptr %factory, ptr %root, ptr %operation)
  ret i32 %state
}

declare void @wf__body_sync_directory_finish(ptr, ptr, ptr, ptr)

define void @wf_std.fs.sync_directory.finish(ptr %result, ptr %factory, ptr %root, ptr %operation) align 64 {
entry:
  call void @wf__body_sync_directory_finish(ptr %result, ptr %factory, ptr %root, ptr %operation)
  ret void
}

declare void @wf__body_stop_listen(ptr, ptr, ptr)

define void @wf_std.process.stop_listen(ptr %result, ptr %factory, ptr %stops) align 64 {
entry:
  call void @wf__body_stop_listen(ptr %result, ptr %factory, ptr %stops)
  ret void
}

declare i32 @wf__body_stop_next_start(ptr, ptr, ptr, ptr, ptr, ptr)
declare void @wf__body_stop_next_finish(ptr, ptr, ptr, ptr, ptr, ptr)

define i32 @wf_std.process.stop_next.start(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_stop_next_start(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation)
  ret i32 %state
}

define void @wf_std.process.stop_next.finish(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation) align 64 {
entry:
  call void @wf__body_stop_next_finish(ptr %result, ptr %factory, ptr %listener, ptr %deadline, ptr %cancel, ptr %operation)
  ret void
}

declare i32 @wf__body_close_stop_listener_start(ptr, ptr, ptr, ptr)
declare void @wf__body_close_stop_listener_finish(ptr, ptr, ptr, ptr)

define i32 @wf_std.process.close_stop_listener.start(ptr %result, ptr %factory, ptr %listener, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_close_stop_listener_start(ptr %result, ptr %factory, ptr %listener, ptr %operation)
  ret i32 %state
}

define void @wf_std.process.close_stop_listener.finish(ptr %result, ptr %factory, ptr %listener, ptr %operation) align 64 {
entry:
  call void @wf__body_close_stop_listener_finish(ptr %result, ptr %factory, ptr %listener, ptr %operation)
  ret void
}


declare void @wf__body_cancel_source(ptr)
define { ptr } @wf_std.time.cancel_source() align 64 {
entry:
  %result = alloca { ptr }, align 8
  call void @wf__body_cancel_source(ptr %result)
  %value = load { ptr }, ptr %result, align 8
  ret { ptr } %value
}

declare void @wf__body_cancel_never(ptr)
define { ptr } @wf_std.time.cancel_never() align 64 {
entry:
  %result = alloca { ptr }, align 8
  call void @wf__body_cancel_never(ptr %result)
  %value = load { ptr }, ptr %result, align 8
  ret { ptr } %value
}

declare void @wf__body_cancel_share(ptr, ptr)
define { ptr } @wf_std.time.cancel_share(ptr %source) align 64 {
entry:
  %result = alloca { ptr }, align 8
  call void @wf__body_cancel_share(ptr %result, ptr %source)
  %value = load { ptr }, ptr %result, align 8
  ret { ptr } %value
}

declare void @wf__body_cancel_watch(ptr, ptr)
define { ptr } @wf_std.time.cancel_watch(ptr %source) align 64 {
entry:
  %result = alloca { ptr }, align 8
  call void @wf__body_cancel_watch(ptr %result, ptr %source)
  %value = load { ptr }, ptr %result, align 8
  ret { ptr } %value
}

declare ptr @wf__body_cancel_state(ptr)
define ptr @wf_std.time.cancel_state(ptr %watch) align 64 {
entry:
  %state = call ptr @wf__body_cancel_state(ptr %watch)
  ret ptr %state
}

declare i32 @wf__body_cancel_fire_start(ptr, ptr, ptr)
define i32 @wf_std.time.cancel_fire.start(ptr %result, ptr %source, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_cancel_fire_start(ptr %result, ptr %source, ptr %operation)
  ret i32 %state
}

declare void @wf__body_cancel_fire_finish(ptr, ptr, ptr)
define void @wf_std.time.cancel_fire.finish(ptr %result, ptr %source, ptr %operation) align 64 {
entry:
  call void @wf__body_cancel_fire_finish(ptr %result, ptr %source, ptr %operation)
  ret void
}

declare void @wf__body_close_cancel_source(ptr)
define i8 @wf_std.time.close_cancel_source(ptr %source) align 64 {
entry:
  call void @wf__body_close_cancel_source(ptr %source)
  ret i8 0
}

declare void @wf__body_close_cancel_watch(ptr)
define i8 @wf_std.time.close_cancel_watch(ptr %source) align 64 {
entry:
  call void @wf__body_close_cancel_watch(ptr %source)
  ret i8 0
}

declare void @wf__body_meter_share(ptr, ptr)

define void @wf_std.process.meter_share(ptr %result, ptr %meter) align 64 {
entry:
  call void @wf__body_meter_share(ptr %result, ptr %meter)
  ret void
}

declare void @wf__body_exit_share(ptr, ptr)

define void @wf_std.process.exit_share(ptr %result, ptr %exit) align 64 {
entry:
  call void @wf__body_exit_share(ptr %result, ptr %exit)
  ret void
}

declare i32 @wf__body_exit_now_start(ptr, ptr, ptr, ptr)
declare void @wf__body_exit_now_finish(ptr, ptr, ptr, ptr)

define i32 @wf_std.process.exit_now.start(ptr %result, ptr %exit, ptr %status, ptr %operation) align 64 {
entry:
  %state = call i32 @wf__body_exit_now_start(ptr %result, ptr %exit, ptr %status, ptr %operation)
  ret i32 %state
}

define void @wf_std.process.exit_now.finish(ptr %result, ptr %exit, ptr %status, ptr %operation) align 64 {
entry:
  call void @wf__body_exit_now_finish(ptr %result, ptr %exit, ptr %status, ptr %operation)
  ret void
}

declare i64 @wf__body_heap_in_use(ptr)

define i64 @wf_std.process.heap_in_use(ptr %meter) align 64 {
entry:
  %bytes = call i64 @wf__body_heap_in_use(ptr %meter)
  ret i64 %bytes
}

declare void @wf__body_resident_bytes(ptr, ptr)

define { i8, i64 } @wf_std.process.resident_bytes(ptr %meter) align 64 {
entry:
  %result = alloca { i8, i64 }, align 8
  call void @wf__body_resident_bytes(ptr %result, ptr %meter)
  %bytes = load { i8, i64 }, ptr %result, align 8
  ret { i8, i64 } %bytes
}

declare i64 @wf__body_release_map_reserve(ptr, ptr)

define i64 @wf_std.process.release_map_reserve(ptr %map, ptr %meter) align 64 {
entry:
  %freed = call i64 @wf__body_release_map_reserve(ptr %map, ptr %meter)
  ret i64 %freed
}

declare i64 @wf__body_release_reserve_of_map(ptr, ptr)

define i64 @wf_std.process.release_map_reserve.map(ptr %map, ptr %meter) align 64 {
entry:
  %freed = call i64 @wf__body_release_reserve_of_map(ptr %map, ptr %meter)
  ret i64 %freed
}

declare void @wf__body_open_files_limit(ptr, ptr)

define void @wf_std.process.open_files_limit(ptr %result, ptr %factory) align 64 {
entry:
  tail call void @wf__body_open_files_limit(ptr %result, ptr %factory)
  ret void
}

declare void @wf__body_raise_open_files_limit(ptr, ptr, i64)

define void @wf_std.process.raise_open_files_limit(ptr %result, ptr %factory, i64 %wanted) align 64 {
entry:
  tail call void @wf__body_raise_open_files_limit(ptr %result, ptr %factory, i64 %wanted)
  ret void
}
