/*
 * Theorem 4 (criterion for tower length at least 4) applied to d_K = -856,
 * K = Q(sqrt(-214)), Yamamura's length-4 example.
 *
 * Verifies, unconditionally:
 *   1. The quartic x^4 - 2x^3 + 5x^2 - 2x - 1 (Yamamura) has Galois group S4 and
 *      discriminant -2^6 * 107, so its splitting field M has quadratic subfield
 *      Q(sqrt(-107)) != K and Gal(KM/K) = S4.
 *   2. F = KM has degree 48 and discriminant 856^24, so F/K is unramified.
 *   3. Cl(F) = C6 (abelianbnfcertify = 1): 2-rank 1.
 *   4. Cl(K) = C6, so F^{A4} is the genus field Q(sqrt(2), sqrt(-107)), and
 *      Cl(Q(sqrt(2), sqrt(-107))) = C3 x C3 (bnfcertify = 1), odd.
 *
 * Run from the extracted abelianbnf 1.0 directory (it reads abelianbnf.gp);
 * about three seconds with PARI/GP 2.19.1.
 */
read("abelianbnf.gp");

chk(cond, msg) = if (!cond, error(msg));

{
  my(q = x^4 - 2*x^3 + 5*x^2 - 2*x - 1, M, F, BF, Bgen);
  chk(polgalois(q)[1] == 24 && nfdisc(q) == -2^6 * 107, "quartic");
  chk(quadclassunit(-856).cyc == [6], "Cl(K)");
  M = nfsplitting(q, 24);
  F = polredbest(polcompositum(M, x^2 + 214)[1]);
  chk(poldegree(F) == 48 && nfdisc(F) == 856^24, "F degree/disc");
  print("F = KM: degree 48, disc = 856^24 (unramified over K)");
  BF = abelianbnfinit(F);
  chk(getcyc(BF) == [6], "Cl(F)");
  chk(abelianbnfcertify(BF) == 1, "cert F");
  print("Cl(F) = [6], abelianbnfcertify = 1");
  Bgen = bnfinit(polredabs(polcompositum(x^2 - 2, x^2 + 107)[1]), 1);
  chk(Bgen.clgp.cyc == [3, 3] && bnfcertify(Bgen) == 1, "Cl(K_gen)");
  print("K_gen = Q(sqrt(2), sqrt(-107)): Cl = [3, 3], bnfcertify = 1");
  print("ALL CHECKS PASSED!");
}
quit;
