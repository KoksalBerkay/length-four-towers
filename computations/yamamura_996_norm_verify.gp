/*
 * Unconditional class groups for d_K = -996, K = Q(sqrt(-249)) (equation (1)
 * of the paper), with Aurel Page's abelianbnf 1.0:
 *   1. F = M(sqrt(-1), sqrt(-3)), M the splitting field of x^4 - 3x^2 - 2x + 1,
 *      has degree 96 and Cl(F) = C6, certified by abelianbnfcertify.
 *   2. The Hilbert class field K1 of K has degree 24 and Cl(K1) = C3,
 *      certified by abelianbnfcertify.
 * Run from the extracted abelianbnf 1.0 directory (it reads abelianbnf.gp):
 *   gp -q -s 64000000 -D parisizemax=8000000000 /path/to/yamamura_996_norm_verify.gp
 * About a minute with PARI/GP 2.19.1.
 */
read("abelianbnf.gp");

chk(cond, msg) = if (!cond, error(msg));

{
  my(f = x^4 - 3*x^2 - 2*x + 1, M, F, BF, K1, B1);
  M = nfsplitting(f, 24);
  F = polredbest(polcompositum(polcompositum(M, x^2 + 1)[1], x^2 + 3)[1]);
  chk(poldegree(F) == 96, "degree of F");
  BF = abelianbnfinit(F);
  chk(getcyc(BF) == [6], "Cl(F)");
  chk(abelianbnfcertify(BF) == 1, "certify F");
  print("F: degree 96, Cl(F) = [6], abelianbnfcertify = 1");
  K1 = polredbest(bnrclassfield(bnfinit(y^2 + 249, 1), , 2));
  chk(poldegree(K1) == 24, "degree of K1");
  B1 = abelianbnfinit(K1);
  chk(getcyc(B1) == [3], "Cl(K1)");
  chk(abelianbnfcertify(B1) == 1, "certify K1");
  print("K1: degree 24, Cl(K1) = [3], abelianbnfcertify = 1");
  print("ALL CHECKS PASSED!");
}
quit;
