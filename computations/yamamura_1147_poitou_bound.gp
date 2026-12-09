/*
 * GRH root-discriminant lower bound used for d_K = -1147.
 *
 * For a totally complex number field of degree n, GRH for its Dedekind zeta
 * function and Weil's explicit formula with an even test function F
 * (F(0) = 1, F >= 0, nonnegative Fourier transform) give, after dropping
 * the nonnegative prime sum and zero sum,
 *
 *   log rd >= gamma + log(8 pi) - int_0^oo (1 - F(x)) / (2 sinh(x/2)) dx
 *             - (4/n) int_0^oo F(x) cosh(x/2) dx.
 *
 * Here F = F_y is Odlyzko's function supported on [-y, y]:
 *   F_y(x) = (1 - |x|/y) cos(pi x/y) + sin(pi |x|/y)/pi.
 * The bound increases with n, so the value at n = 6336 holds for all n >= 6336.
 *
 * Run with: <path-to-PARI>/gp -q computations/yamamura_1147_poitou_bound.gp
 */

\p 60
F(x, y) = (1 - x/y) * cos(Pi*x/y) + sin(Pi*x/y)/Pi;
lb(n, y) = Euler + log(8*Pi) - intnum(x = 0, y, (1 - F(x, y))/(2*sinh(x/2))) + log(tanh(y/4)) - (4/n) * intnum(x = 0, y, F(x, y)*cosh(x/2));

{
  my(b = exp(lb(6336, 16.2)), r = sqrt(1147));
  print("y = 16.2, n = 6336: rd >= ", b);
  print("sqrt(1147)            = ", r);
  if (b <= r + 10^-20, error("bound fails"));
  print("Asymptotic GRH constant exp(gamma + log 8pi) = ", exp(Euler + log(8*Pi)));
  my(b2 = exp(lb(2400, 14.4)));
  print("Cross-check for d = -996: y = 14.4, n = 2400: rd >= ", b2, " > sqrt(996) = ", sqrt(996));
  if (b2 <= sqrt(996), error("cross-check fails"));
  print("ALL CHECKS PASSED!");
}
quit;
