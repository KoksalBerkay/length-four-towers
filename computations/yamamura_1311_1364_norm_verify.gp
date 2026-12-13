/*
 * Class groups for d_K = -1311 and d_K = -1364 (Section "Two more fields" of the paper),
 * with Aurel Page's abelianbnf 1.0:
 *   1. The Hilbert class field K1 of K has degree 56, discriminant |d_K|^28 and Cl(K1) = C3
 *      (abelianbnfinit, then abelianbnfcertify unless NOCERT is set).
 *   2. The field E of degree 192 (the splitting field of P32) has Cl(E) = C7 under GRH
 *      (abelianbnfinit).
 * Cl(F) = C14 is certified by computations/criterion_survey/certify_hits.gp.
 *
 * abelianbnfinit first calls galoisinit on the polynomial of E, which runs out of memory in
 * degree 192. This script therefore computes the Galois group with galoissplittinginit and
 * hands it over: after reading abelianbnf.gp it re-reads the source of abgaloisanalysis from
 * the local copy of abelianbnf.gp, replaces the single line
 *     gal = galoisinit(pol);
 * by a line that uses the precomputed group PRECOMPGAL when pol is its polynomial, and
 * evaluates the result. Nothing else in abelianbnf is changed.
 *
 * Run from the extracted abelianbnf 1.0 directory (it reads abelianbnf.gp), one field at a time:
 *   DK=-1311 gp -q -s 64000000 -D parisizemax=12000000000 /path/to/yamamura_1311_1364_norm_verify.gp
 *   DK=-1364 gp -q -s 64000000 -D parisizemax=12000000000 /path/to/yamamura_1311_1364_norm_verify.gp
 * Set NOCERT=1 to skip the certification of Cl(K1).
 * With PARI/GP 2.19.1: Cl(K1) takes seconds and Cl(E) 15 to 25 minutes. The certification of
 * Cl(K1) takes about 30 minutes for -1311 and about 6.4 hours for -1364.
 */
default(nbthreads, 4);
default(threadsizemax, 2000000000);
read("abelianbnf.gp");

chk(cond, msg) = if (!cond, error(msg));

/* Patch abgaloisanalysis to accept a precomputed Galois group (see the header). */
PRECOMPGAL = 0;
{
  my(L = readstr("abelianbnf.gp"), i0 = 0, i1 = 0, n = 0, S = "",
     old = "  gal = galoisinit(pol);",
     new = "  gal = if (PRECOMPGAL != 0 && PRECOMPGAL.pol == pol, PRECOMPGAL, galoisinit(pol));");
  for (i = 1, #L, if (L[i] == "abgaloisanalysis(pol) =", i0 = i; break));
  chk(i0 > 0, "abgaloisanalysis not found in abelianbnf.gp");
  for (i = i0, #L, if (L[i] == "};", i1 = i; break));
  for (i = i0, i1, my(l = L[i]); if (l == old, l = new; n++); S = concat(S, concat(l, "\n")));
  chk(n == 1, "unexpected abelianbnf.gp: the galoisinit line was not found exactly once");
  eval(S);
}

{
P32_1311 = x^32 - 6*x^31 + 13*x^30 - 33*x^28 - 80*x^27 + 781*x^26 - 2695*x^25 + 6443*x^24
  - 11763*x^23 + 15686*x^22 - 13521*x^21 + 5335*x^20 + 873*x^19 + 3781*x^18 - 18952*x^17
  + 32150*x^16 - 22050*x^15 - 15516*x^14 + 44697*x^13 - 25222*x^12 - 19783*x^11 + 29887*x^10
  + 1848*x^9 - 23288*x^8 + 10280*x^7 + 9269*x^6 - 10400*x^5 + 1411*x^4 + 2999*x^3
  - 1542*x^2 - 153*x + 277;
}

{
P32_1364 = x^32 + 2*x^30 - 22*x^29 + 26*x^28 - 54*x^27 + 321*x^26 - 632*x^25 + 763*x^24
  - 1834*x^23 + 4422*x^22 - 7376*x^21 + 12231*x^20 - 20676*x^19 + 29323*x^18 - 40494*x^17
  + 62301*x^16 - 91810*x^15 + 129252*x^14 - 183964*x^13 + 239896*x^12 - 270224*x^11
  + 271085*x^10 - 238626*x^9 + 170972*x^8 - 94708*x^7 + 39363*x^6 - 10444*x^5 + 184*x^4
  + 870*x^3 - 62*x^2 - 110*x + 25;
}

{
  my(dK = if (getenv("DK"), eval(getenv("DK")), -1311), BK, P1, A1, P32, A);
  chk(dK == -1311 || dK == -1364, "set DK to -1311 or -1364");
  print("=== d_K = ", dK, " ===");
  BK = bnfinit(y^2 - dK, 1);
  chk(BK.clgp.cyc == [14, 2], "Cl(K)");
  P1 = polredbest(bnrclassfield(BK, , 2));
  chk(poldegree(P1) == 56 && nfdisc(P1) == abs(dK)^28, "K1");
  gettime();
  A1 = abelianbnfinit(P1);
  chk(getcyc(A1) == [3], "Cl(K1)");
  print("K1: degree 56, disc |d_K|^28, Cl(K1) = [3] (", gettime(), " ms)");
  if (!getenv("NOCERT"),
    chk(abelianbnfcertify(A1) == 1, "certify K1");
    print("abelianbnfcertify(K1) = 1 (", gettime(), " ms)"));
  P32 = if (dK == -1311, P32_1311, P32_1364);
  PRECOMPGAL = galoissplittinginit(P32, 192);
  chk(poldegree(PRECOMPGAL.pol) == 192, "degree of E");
  print("E: splitting field of P32, degree 192 (", gettime(), " ms)");
  A = abelianbnfinit(PRECOMPGAL.pol);
  chk(getcyc(A) == [7], "Cl(E)");
  print("Cl(E) = [7] under GRH (", gettime(), " ms)");
  print("ALL CHECKS PASSED!");
}
quit;
