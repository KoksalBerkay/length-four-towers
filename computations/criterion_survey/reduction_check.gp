/*
 * Reduction for survey fields whose F = M K2 is too large (or whose Cl(F) has
 * 2-rank > 1).  Let F0 = M K (degree 48, Gal(F0/K) = S4) and k0 = K(sqrt D) =
 * F0^{A4}.  If F0 has an unramified quadratic extension E0, Galois over K,
 * that is not of the form F0 k'' with k''/k0 quadratic, then E = E0 K2 is an
 * unramified quadratic extension of F = M K2, Galois over K, and Theorem 4
 * applies as soon as h(K2) is odd.
 * The split extensions F0 k'' are exactly the characters chi'' o N_{F0/k0}
 * with chi'' a Gal(k0/K)-invariant quadratic character of Cl(k0); so a
 * non-split E0 exists iff dim V > dim S, where V is the space of
 * Gal(F0/K)-invariant quadratic characters of Cl(F0) and S that of
 * Gal(k0/K)-invariant quadratic characters of Cl(k0).
 * Uses bnfinit (GRH-conditional).  Load after the functions of
 * criterion_survey.gp (pdiscs, splits, chiclass, vmod).
 */
/* candidates: [D, L] passing the cheap tests of criterion_survey.gp */
cands(d) = {
  my(bnf = bnfinit(y^2 - d, 1), P = pdiscs(d), r = #P, out = List());
  forvec(e = vector(r, i, [0, 1]),
    my(D = prod(i = 1, r, if (e[i], P[i], 1)));
    if (D != 1 && D != d && quadclassunit(D).no % 3 == 0,
      my(oddp = select(p -> p != 2, factor(abs(d))[,1]~), free = select(p -> D % p != 0, oddp), mlist = List());
      forvec(f = vector(#free, i, [0, 1]),
        my(mo = prod(i = 1, #free, if (f[i], free[i], 1)));
        for (a = 0, 3, my(N = abs(D) * (2^a * mo)^2);
          if (valuation(N, 2) <= 6 && (d % 2 == 0 || a == 0), listput(mlist, N))));
      foreach(mlist, N, foreach(nflist("S4", N, -1), L,
        if (nfdisc(L) * sign(D) > 0 && core(nfdisc(L)) == core(D),
          my(ok = 1, dl = nfdisc(L));
          foreach(factor(abs(dl))[,1], p,
            my(ps = select(s -> s % p == 0, P));
            if (#ps != 1, ok = 0; break);
            if (valuation(nfdisc(polcompositum(L, x^2 - ps[1])[1]), p) != 4 * valuation(ps[1], p), ok = 0; break));
          if (ok && splits(bnf, D), listput(out, [D, L])))))));
  Vec(out);
}

/* dimension of quadratic characters of Cl(bnf) fixed by the automorphisms in pols */
invdim(bnf, pols) = {
  my(cyc = bnf.cyc, idx = select(i -> cyc[i] % 2 == 0, [1..#cyc]), r = #idx);
  if (r == 0, return(0));
  my(act(pol) = matconcat(vector(r, a, my(h = nfgaloisapply(bnf, pol, bnf.gen[idx[a]]), e = bnfisprincipal(bnf, h, 0)); Mod(vector(r, b, e[idx[b]])~, 2))));
  r - matrank(matconcat(apply(pol -> act(pol) - matid(r), pols)));
}

/* automorphisms (as polynomials) of the Galois field bnf fixing sqrt(d) */
fixing(bnf, d) = {
  my(G = galoisinit(bnf), T = varhigher("t"), s = nfalgtobasis(bnf, lift(nfroots(bnf, T^2 - d)[1])));
  select(pol -> nfalgtobasis(bnf, nfgaloisapply(bnf, pol, s)) == s, apply(g -> galoispermtopol(G, g), G.group));
}

reduce1(d, D, L) = {
  my(t = getabstime(), F0 = polredbest(polcompositum(nfsplitting(L, 24), x^2 - d)[1]), b0 = bnfinit(F0, 1));
  my(V = invdim(b0, fixing(b0, d)));
  my(k0 = polredabs(polcompositum(x^2 - d, x^2 - D)[1]), bk = bnfinit(k0, 1), S = invdim(bk, fixing(bk, d)));
  [d, D, L, Str("Cl(F0) = ", b0.cyc, ", Cl(k0) = ", bk.cyc, ", dim V = ", V, ", dim S = ", S, if (V > S, " -> non-split E0 exists", " -> no non-split E0")), getabstime() - t];
}

/* Same test one level up: F1 = M K_gen and k1 = K_gen (degree 96 when K has
   three prime discriminants).  A non-split E1/F1 gives E = E1 K2 as before. */
gen1(d) = {
  my(P = pdiscs(d), g = x^2 - P[1]);
  for (i = 2, #P - 1, g = polredabs(polcompositum(g, x^2 - P[i])[1]));
  polredabs(polcompositum(g, x^2 - d)[1]);
}
reduce2(d, D, L) = {
  my(t = getabstime(), kg = gen1(d), F1 = polredbest(polcompositum(nfsplitting(L, 24), kg)[1]), b1 = bnfinit(F1, 1));
  my(V = invdim(b1, fixing(b1, d)));
  my(bk = bnfinit(kg, 1), S = invdim(bk, fixing(bk, d)));
  [d, D, L, Str("[F1:Q] = ", poldegree(F1), ", Cl(F1) = ", b1.cyc, ", Cl(K_gen) = ", bk.cyc, ", dim V = ", V, ", dim S = ", S, if (V > S, " -> non-split E1 exists", " -> no non-split E1")), getabstime() - t];
}
