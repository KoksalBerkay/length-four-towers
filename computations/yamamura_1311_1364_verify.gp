/*
 * Reproducible PARI/GP verification for the length-4 towers of
 *   K = Q(sqrt(-1311)), d_K = -1311 = (-3) * (-19) * (-23), and
 *   K = Q(sqrt(-341)),  d_K = -1364 = (-4) * (-11) * (-31).
 * For each field, with the data (f, a1, a2, D) below:
 *   1. Cl(K) = C14 x C2 (certified); the genus field Q(sqrt(a1), sqrt(a2), sqrt(D))
 *      has Cl = C21 (certified).
 *   2. f is a quartic with Galois group S4 and quadratic resolvent field Q(sqrt(D));
 *      K16 = Q(theta)(sqrt(a1), sqrt(a2)), f(theta) = 0, has degree 16 and Cl(K16) = 1
 *      (certified).
 *   3. Explicit degree-32 polynomial P32 (from bnrclassfield over K16):
 *      - irreducible of degree 32, and E32 = Q[x]/(P32) contains K16,
 *      - E64 = E32(sqrt(D)) has degree 64 and nfdisc(E64) = |d_K|^32
 *        (so E64/K is everywhere unramified).
 *   4. Galois group: galoissplittinginit(P32, 192) returns the splitting field E of P32,
 *      of degree 192 over Q, and the subgroup Gal(E/K) of order 96 is SmallGroup(96, 191).
 *      The same computation for the polynomial P32 of d_K = -996 (Section "An explicit
 *      defining polynomial for E" of the paper; Gal(E/K) = T96 by Theorem 1(a)) also gives
 *      SmallGroup(96, 191).
 *
 * Run with: gp -q -s 64000000 -D parisizemax=4000000000 computations/yamamura_1311_1364_verify.gp
 * (about 30 seconds with PARI/GP 2.19.1).
 * Cl(F) = C14 for the degree-96 field F = M(sqrt(a1), sqrt(a2)) is certified by
 * computations/criterion_survey/certify_hits.gp; Cl(K1) = C3 and Cl(E) = C7 are computed by
 * computations/yamamura_1311_1364_norm_verify.gp.
 */

chk(cond, msg) = if (!cond, error(msg));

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

/* The polynomial P32 of the paper for d_K = -996. */
{
P32_996 = x^32 - 10*x^31 + 47*x^30 - 150*x^29 + 381*x^28 - 812*x^27 + 1535*x^26 - 2752*x^25
  + 4654*x^24 - 7136*x^23 + 10221*x^22 - 13930*x^21 + 17779*x^20 - 20958*x^19 + 23578*x^18
  - 24966*x^17 + 25050*x^16 - 22906*x^15 + 20888*x^14 - 16766*x^13 + 13472*x^12 - 9344*x^11
  + 6760*x^10 - 4050*x^9 + 2394*x^8 - 1358*x^7 + 626*x^6 - 292*x^5 + 128*x^4 - 42*x^3
  + 16*x^2 - 6*x + 1;
}

/* [d_K, f, a1, a2, D, P32, primes dividing d_K] */
{
DATA = [
  [-1311, x^4 + 14*x^2 - 152*x + 201, -3, -19, -23, P32_1311, [3, 19, 23]],
  [-1364, x^4 - 26*x^2 - 88*x - 95, -1, -11, -31, P32_1364, [2, 11, 31]]
];
}

/* Gal(E/K) as a SmallGroup id: E = splitting field of P32, K = Q(sqrt(dK)). */
galEK(P32, dK) =
{
  my(G = galoissplittinginit(P32, 192), S, id = 0);
  chk(poldegree(G.pol) == 192 && vecprod(Vec(G.orders)) == 192, "splitting field degree");
  S = galoissubgroups(G);
  for (i = 1, #S,
    if (vecprod(Vec(S[i][2])) == 96 && nfdisc(galoisfixedfield(G, S[i], 1)) == dK,
      id = galoisidentify(S[i]); break));
  chk(id != 0, "Gal(E/K) not found");
  id;
}

{
for (t = 1, #DATA,
  my([dK, f, a1, a2, D, P32, pr] = DATA[t], BK, Bgen, p16, B16, d32, d64, id);
  print("=== d_K = ", dK, " ===");
  BK = bnfinit(y^2 - dK, 1);
  chk(BK.disc == dK && BK.clgp.cyc == [14, 2] && bnfcertify(BK) == 1, "Cl(K)");
  print("K: disc = ", BK.disc, ", Cl(K) = ", BK.clgp.cyc, ", bnfcertify = 1");
  chk(coredisc(a1) * coredisc(a2) * coredisc(D) == dK, "prime discriminants");
  Bgen = bnfinit(polredabs(polcompositum(polcompositum(x^2 - a1, x^2 - a2)[1], x^2 - D)[1]), 1);
  chk(Bgen.clgp.cyc == [21] && bnfcertify(Bgen) == 1, "Cl(K_gen)");
  print("K_gen = Q(sqrt(", a1, "), sqrt(", a2, "), sqrt(", D, ")): Cl = [21], bnfcertify = 1");

  chk(polgalois(f)[1] == 24, "Gal(f) = S4");
  chk(coredisc(nfdisc(f)) == D, "quadratic resolvent Q(sqrt(D))");
  print("f = ", f, ": Gal = S4, nfdisc = ", nfdisc(f), ", resolvent Q(sqrt(", D, "))");
  p16 = polredbest(polcompositum(polredbest(polcompositum(f, x^2 - a1)[1]), x^2 - a2)[1]);
  chk(poldegree(p16) == 16, "K16 degree");
  B16 = bnfinit(p16, 1);
  chk(B16.clgp.cyc == [] && bnfcertify(B16) == 1, "Cl(K16)");
  print("K16: degree 16, nfdisc = ", factor(B16.disc), ", Cl(K16) = 1, bnfcertify = 1");

  chk(poldegree(P32) == 32 && polisirreducible(P32), "P32 irreducible");
  chk(nfisincl(p16, P32) != 0, "K16 in E32");
  d32 = nfdisc([P32, pr]);
  d64 = nfdisc([polcompositum(P32, x^2 - D)[1], pr]);
  chk(d64 == abs(dK)^32, "E64 unramified over K");
  print("E32: irreducible, contains K16, nfdisc = ", factor(d32));
  print("E64 = E32(sqrt(", D, ")): degree 64, nfdisc = |d_K|^32");

  id = galEK(P32, dK);
  chk(id == [96, 191], "Gal(E/K)");
  print("Gal(E/Q) has order 192 and Gal(E/K) = SmallGroup", id, "\n");
);
print("=== d_K = -996 (control: Gal(E/K) = T96 by Theorem 1(a)) ===");
id = galEK(P32_996, -996);
chk(id == [96, 191], "T96");
print("Gal(E/K) = SmallGroup", id, ", so T96 = SmallGroup(96, 191)");
print("ALL CHECKS PASSED!");
quit;
}
