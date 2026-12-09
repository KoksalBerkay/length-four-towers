/*
 * Unconditional certification of the survey hits for Theorem 4.
 * For each [d, L] in HITS (L an S4 quartic from results.tsv):
 *   0. Cl(K) is certified (bnfcertify) and its 2-part is elementary abelian,
 *      so Gal(M K2 / K) = S4 x Lambda for every S4-field M with
 *      Q(sqrt d_M) != K inside K2.
 *   1. K2 (2-Hilbert class field of K = Q(sqrt d)) has odd class number,
 *      certified by bnfcertify.
 *   2. L(sqrt p*)/Q(sqrt p*) is unramified above every p | d_L (exact
 *      discriminant computation), so F = M K2 is unramified over K.
 *   3. Cl(F) has 2-rank exactly 1, certified by abelianbnfcertify; the unique
 *      unramified quadratic extension E of F is then Galois over Q.
 * Writes one line per hit to OUT, skipping hits already recorded there.
 * Run from the abelianbnf 1.0 directory (see run_certify.sh).
 */
read("abelianbnf.gp");

pdiscs(d) = {
  my(f = factor(abs(d))[,1], v = List(), q = d);
  for (i = 1, #f, my(p = f[i]); if (p != 2, my(s = if (p % 4 == 1, p, -p)); listput(v, s); q /= s));
  if (abs(q) != 1, listput(v, q));
  Vec(v);
}

cert1(d, L) = {
  my(bnf = bnfinit(y^2 - d, 1), cyc = bnf.cyc, P = pdiscs(d), K2, B2, dl, M, F, BF, cF, ok = 1);
  if (bnfcertify(bnf) != 1, return([d, "FAIL cert K"]));
  if (#select(t -> valuation(t, 2) > 1, cyc) > 0, return([d, "FAIL 2-part of Cl(K) not elementary", cyc]));
  K2 = polredbest(bnrclassfield(bnf, 2^valuation(cyc[1], 2), 2));
  B2 = bnfinit(K2, 1);
  if (B2.no % 2 == 0 || bnfcertify(B2) != 1, return([d, "FAIL K2", B2.cyc]));
  dl = nfdisc(L);
  foreach(factor(abs(dl))[,1], p,
    my(ps = select(s -> s % p == 0, P), C = polcompositum(L, x^2 - ps[1])[1]);
    if (#ps != 1 || valuation(nfdisc(C), p) != 4 * valuation(ps[1], p), ok = 0));
  if (!ok, return([d, "FAIL local"]));
  M = nfsplitting(L, 24);
  F = polredbest(polcompositum(M, K2)[1]);
  BF = abelianbnfinit(F); cF = getcyc(BF);
  if (#select(t -> t % 2 == 0, cF) != 1, return([d, "FAIL 2-rank", cF]));
  if (abelianbnfcertify(BF) != 1, return([d, "FAIL cert F", cF]));
  [d, "CERTIFIED", Str("Cl(K) = ", cyc, ", Cl(K2) = ", B2.cyc, ", Cl(F) = ", cF, ", [F:Q] = ", poldegree(F))];
}

{
  my(done = Set(apply(eval, select(s -> s != "", externstr(Str("cut -f1 ", OUT, " 2>/dev/null"))))));
  foreach(HITS, h,
    if (!setsearch(done, h[1]),
      my(t = getabstime(), res = iferr(alarm(UNIT, cert1(h[1], h[2])), E, [h[1], "TIMEOUT/ERROR", Str(E)]));
      write(OUT, Str(h[1], "\t", res, "\t", getabstime() - t, "ms"))));
}
quit;
