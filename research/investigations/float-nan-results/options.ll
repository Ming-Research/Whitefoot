; One operation of each option, for counting the instructions it takes.
define double @add_plain(double %a, double %b) {
  %r = fadd double %a, %b
  ret double %r
}
define double @add_fixed_nan(double %a, double %b) {
  %r = fadd double %a, %b
  %n = fcmp uno double %r, %r
  %s = select i1 %n, double 0x7FF8000000000000, double %r
  ret double %s
}
define i64 @bits_plain(double %a) {
  %r = bitcast double %a to i64
  ret i64 %r
}
define i64 @bits_one_nan(double %a) {
  %b = bitcast double %a to i64
  %n = fcmp uno double %a, %a
  %s = select i1 %n, i64 9221120237041095680, i64 %b
  ret i64 %s
}
define double @copysign_plain(double %a, double %b) {
  %r = call double @llvm.copysign.f64(double %a, double %b)
  ret double %r
}
define double @copysign_one_nan(double %a, double %b) {
  %n = fcmp uno double %b, %b
  %s = select i1 %n, double 0.0, double %b
  %r = call double @llvm.copysign.f64(double %a, double %s)
  ret double %r
}
define void @axpy_plain(ptr noalias %x, ptr noalias %y, double %k, i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %j, %loop ]
  %px = getelementptr double, ptr %x, i64 %i
  %py = getelementptr double, ptr %y, i64 %i
  %vx = load double, ptr %px
  %vy = load double, ptr %py
  %m = fmul double %vx, %k
  %r = fadd double %m, %vy
  store double %r, ptr %py
  %j = add nuw i64 %i, 1
  %c = icmp ult i64 %j, %n
  br i1 %c, label %loop, label %done
done:
  ret void
}
declare double @llvm.copysign.f64(double, double)
