/*
 * Survey: for which imaginary quadratic K does Theorem 4 (criterion for tower
 * length >= 4) apply with an unramified S4-extension of K that comes from an
 * S4 quartic field over Q?
 *
 * For each fundamental discriminant d < 0 with dmin <= |d| <= dmax:
 *   1. A2 = 2-part of Cl(K); K2 = 2-Hilbert class field (fixed field of the
 *      odd part).  (Computed last, only when step 2-4 leave a candidate.)  Theorem 4 forces k = E^B to contain K2 and h(k) odd, and
 *      odd-degree enlargements of k do not change the parity question, so the
 *      test is: h(K2) odd.
 *   2. Every quartic L with MK2/K2 unramified has d_L = D m^2, where D is a
 *      fundamental discriminant built from prime discriminants of d with
 *      D != d and 3 | h(D) (the cubic resolvent is unramified over Q(sqrt D)),
 *      v_p(d_L) <= 2 for odd p | d, v_2(d_L) <= 6, and no other primes.
 *      These d_L are listed exactly with nflist.
 *   3. Local test: for each p | d_L, L(sqrt p*) / Q(sqrt p*) is unramified
 *      above p, where p* is the prime discriminant of d at p.
 *   4. Gal(MK2/K) = S4 x Lambda needs a class of order 2 in Cl(K) on which
 *      the genus character of D is -1 (automatic if A2 is elementary).
 *   5. F = M K2: Cl(F) via abelianbnf (GRH-conditional here).  If its 2-rank
 *      is 1, the unique unramified quadratic E/F is Galois over Q and
 *      Theorem 4 applies.  2-rank >= 2 is flagged for a closer look.
 *
 * Output: one line per discriminant appended to OUT; discriminants already in
 * OUT are skipped, so an interrupted run resumes where it stopped.  Each
 * discriminant runs under alarm(UNIT) seconds.
 * Run from the abelianbnf 1.0 directory with
 *   gp -q -s 2G -D dmin=..,dmax=..  (see run_survey.sh)
 */
read("abelianbnf.gp");

/* prime discriminants of d, computed robustly: odd ones are +-p, 2-part is the rest */
pdiscs(d) = {
  my(f = factor(abs(d))[,1], v = List(), q = d);
  for (i = 1, #f, my(p = f[i]); if (p != 2, my(s = if (p % 4 == 1, p, -p)); listput(v, s); q /= s));
  if (abs(q) != 1, listput(v, q));
  Vec(v);
}

vmod(c, cyc) = vector(#cyc, i, c[i] % cyc[i])~;

chiclass(bnf, D, c) = {
  /* genus character of D on the class c (vector in bnf.cyc coordinates):
     find a split prime p, coprime to D, whose prime ideal lies in class c */
  forprime(p = 3, 10^6,
    if (kronecker(bnf.disc, p) == 1 && D % p != 0,
      my(P = idealprimedec(bnf, p)[1], e = bnfisprincipal(bnf, P, 0));
      if (e == c, return(kronecker(D, p)));
      if (e == vmod(-c, bnf.cyc), return(kronecker(D, p)))));
  error("chiclass: no prime found");
}

splits(bnf, D) = {
  /* is there a class of order exactly 2 with chi_D = -1 ? */
  my(cyc = bnf.cyc, n = #cyc, gens = List());
  for (i = 1, n, if (cyc[i] % 2 == 0, my(c = vector(n)); c[i] = cyc[i] / 2; listput(gens, c~)));
  forvec(e = vector(#gens, i, [0, 1]),
    if (e != vector(#gens),
      my(c = vmod(sum(i = 1, #gens, e[i] * gens[i]), cyc));
      if (c != vector(n)~ && chiclass(bnf, D, c) == -1, return(1))));
  0;
}

survey1(d) = {
  my(bnf = bnfinit(y^2 - d, 1), cyc = bnf.cyc, a2 = [], P, r, K2 = 0, B2, hits = List(), notes = List());
  a2 = select(t -> t > 1, apply(t -> 2^valuation(t, 2), cyc));
  if (#a2 == 0, return([d, cyc, "no 2-part", []]));
  P = pdiscs(d); r = #P;
  /* K2 is computed only when a candidate quartic survives the cheap tests */
  /* candidate D: products of a nonempty proper subset of P, D != d */
  forvec(e = vector(r, i, [0, 1]),
    my(D = prod(i = 1, r, if (e[i], P[i], 1)));
    if (D != 1 && D != d && quadclassunit(D).no % 3 == 0,
      my(oddp = select(p -> p != 2, factor(abs(d))[,1]~), mlist = List());
      /* m = 2^a * prod of odd p|d, p !| D */
      my(free = select(p -> D % p != 0, oddp));
      forvec(f = vector(#free, i, [0, 1]),
        my(mo = prod(i = 1, #free, if (f[i], free[i], 1)));
        for (a = 0, 3,
          my(N = abs(D) * (2^a * mo)^2);
          if (valuation(N, 2) <= 6 && (d % 2 == 0 || a == 0), listput(mlist, N))));
      foreach(mlist, N,
        foreach(nflist("S4", N, -1), L,
          if (nfdisc(L) * sign(D) > 0 && core(nfdisc(L)) == core(D),
            my(ok = 1, dl = nfdisc(L));
            foreach(factor(abs(dl))[,1], p,
              my(ps = select(s -> s % p == 0, P));
              if (#ps != 1, ok = 0; break);
              my(C = polcompositum(L, x^2 - ps[1])[1]);
              if (valuation(nfdisc(C), p) != 4 * valuation(ps[1], p), ok = 0; break));
            if (ok,
              if (!splits(bnf, D), listput(notes, Str("D=", D, " L=", L, ": Gal(MK2/K) not S4 x Lambda")); next);
              if (K2 == 0, K2 = polredbest(bnrclassfield(bnf, 2^valuation(cyc[1], 2), 2)); B2 = bnfinit(K2, 1));
              if (B2.no % 2 == 0, return([d, cyc, Str("h(K2) even: Cl(K2) = ", B2.cyc), []]));
              my(M = nfsplitting(L, 24), F = polredbest(polcompositum(M, K2)[1]), BF = abelianbnfinit(F), cF = getcyc(BF));
              my(rk = #select(t -> t % 2 == 0, cF));
              listput(hits, [D, dl, L, poldegree(F), cF, rk])))))));
  if (#hits == 0 && #notes == 0, return([d, cyc, "no S4 candidate", []]));
  [d, cyc, if (K2 == 0, "K2 not needed", Str("h(K2) odd: Cl(K2) = ", B2.cyc)), Vec(hits), Vec(notes)];
}

{
  my(done = Set(), S = externstr(Str("cut -f1 ", OUT, " 2>/dev/null")));
  done = Set(apply(eval, select(s -> s != "", S)));
  forstep(n = dmin, dmax, 1,
    my(d = -n);
    if (isfundamental(d) && !setsearch(done, d),
      my(t = getabstime(), res = iferr(alarm(UNIT, survey1(d)), E, [d, "TIMEOUT/ERROR", Str(E), []]));
      write(OUT, Str(d, "\t", res, "\t", getabstime() - t, "ms"))));
}
quit;
