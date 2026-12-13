/*
 * GRH root-discriminant lower bounds used for d_K = -1311 and d_K = -1364.
 *
 * Same explicit formula and test function as yamamura_1147_poitou_bound.gp:
 *   log rd >= gamma + log(8 pi) - int_0^oo (1 - F(x)) / (2 sinh(x/2)) dx
 *             - (4/n) int_0^oo F(x) cosh(x/2) dx,
 * with Odlyzko's F_y supported on [-y, y]. The bound increases with n.
 *
 *   d = -1311: y = 19.0, n = 24192 = 18 * 1344 gives rd > sqrt(1311),
 *              so [K_ur : Q] < 24192 and |Gal(K_ur / EH)| <= 17.
 *   d = -1364: y = 20.0, n = 40320 = 30 * 1344 gives rd > sqrt(1364),
 *              so [K_ur : Q] < 40320 and |Gal(K_ur / EH)| <= 29.
 *
 * For comparison, the same bound for the other five fields of the search that are left open
 * (d = -1403, -1415, -1419, -1643, -1668) only gives caps above 60000; see the second block.
 * These caps were found by minimizing over y in steps of 0.25.
 *
 * Run with: <path-to-PARI>/gp -q computations/yamamura_1311_1364_poitou_bound.gp
 */

\p 60
F(x, y) = (1 - x/y) * cos(Pi*x/y) + sin(Pi*x/y)/Pi;
lb(n, y) = Euler + log(8*Pi) - intnum(x = 0, y, (1 - F(x, y))/(2*sinh(x/2))) + log(tanh(y/4)) - (4/n) * intnum(x = 0, y, F(x, y)*cosh(x/2));

{
  my(b1 = exp(lb(24192, 19.0)), b2 = exp(lb(40320, 20.0)));
  print("d = -1311: y = 19.0, n = 24192: rd >= ", b1, " > sqrt(1311) = ", sqrt(1311));
  if (b1 <= sqrt(1311), error("bound fails for -1311"));
  print("d = -1364: y = 20.0, n = 40320: rd >= ", b2, " > sqrt(1364) = ", sqrt(1364));
  if (b2 <= sqrt(1364), error("bound fails for -1364"));
  print("Caps for the fields left open (not used in any proof):");
  foreach([[-1403, 61387, 20.75], [-1415, 70417, 21.0], [-1419, 73759, 21.25],
           [-1643, 2709245, 28.25], [-1668, 4915891, 29.5]], r,
    my([d, n, y] = r, b = exp(lb(n, y)));
    if (b <= sqrt(-d), error(Str("bound fails for ", d)));
    printf("d = %d: y = %.2f, n = %d: rd >= %.10f > sqrt(%d) = %.10f\n", d, y, n, b, -d, sqrt(-d)));
  print("ALL CHECKS PASSED!");
}
quit;
