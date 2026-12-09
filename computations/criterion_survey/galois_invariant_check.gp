/*
 * For a survey hit whose field F = M K2 has Cl(F) of 2-rank > 1: dimension of
 * the space of quadratic characters of Cl(F) fixed by Gal(F/Q).  A nonzero
 * fixed character gives an unramified quadratic E/F that is Galois over Q, so
 * Theorem 4 applies.  Uses bnfinit (GRH-conditional).
 * Run: gp -q -s 64M -D parisizemax=8G computations/criterion_survey/galois_invariant_check.gp
 */
galinv(d, L) = {
  my(M = nfsplitting(L, 24), K2, F, bnf, G, cyc);
  K2 = polredbest(bnrclassfield(bnfinit(y^2 - d, 1), 2^valuation(quadclassunit(d).cyc[1], 2), 2));
  F = polredbest(polcompositum(M, K2)[1]);
  bnf = bnfinit(F, 1); cyc = bnf.cyc;
  G = galoisinit(bnf);
  my(idx = select(i -> cyc[i] % 2 == 0, [1..#cyc]), r = #idx);
  my(act(pol) = matconcat(vector(r, a, my(h = nfgaloisapply(bnf, pol, bnf.gen[idx[a]]), e = bnfisprincipal(bnf, h, 0)); Mod(vector(r, b, e[idx[b]])~, 2))));
  my(A = matconcat(apply(g -> act(galoispermtopol(G, g)) - matid(r), G.group)));
  print("d = ", d, ": Cl(F) = ", cyc, ", [F:Q] = ", poldegree(F), ", |Gal(F/Q)| = ", #G.group,
        ", Gal(F/Q)-invariant quadratic characters: dimension ", r - matrank(A));
}
galinv(-1219, x^4 - 74*x^2 - 424*x - 751);
quit;
