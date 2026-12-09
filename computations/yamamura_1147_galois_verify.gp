/*
 * Galois group of the degree-96 field E' for d_K = -1147 (no GRH, no abelianbnf).
 *
 * Verifies:
 *   1. F'_24 (a quadratic unramified extension of L12 inside F') has Cl = C12,
 *      so it has a unique unramified cyclic quartic extension E'; E' has
 *      degree 96 and discriminant 1147^48, and is Galois over Q.
 *   2. P16 has all 16 of its roots in E' (so E'_16 is a subfield of E'), only
 *      the identity of Gal(E'/Q) fixes all of them (so the normal closure of
 *      E'_16 is E'), and E'_32 = E'_16(sqrt(-31)) contains sqrt(-1147).
 *   3. An explicit isomorphism T'_96 -> Gal(E'/Q), where
 *      T'_96 = { (g, e) : g in GL2(F3), e in {0,1} } with
 *      (g1, e1)(g2, e2) = (g1 alpha^e1(g2) (-I)^(e1 e2), e1 + e2),
 *      alpha(g) = det(g) g (the diagonal subgroup {(g, e, e)} of T_J).
 *      The map is built by breadth-first search on generators and checked to be
 *      a bijection with phi(t x) = phi(t) phi(x) for all t and all generators x.
 *   4. Gal(E'/K') corresponds to {(g, e) : det g = (-1)^e} or {(g, 0)}, each of
 *      which is isomorphic to GL2(F3).
 *
 * Run with: <path-to-PARI>/gp -q -s 1000000000 -D parisizemax=6000000000 \
 *             computations/yamamura_1147_galois_verify.gp
 * (In some shells "gp" is an alias for "git push"; call PARI by its full path.)
 */

chk(cond, msg) = if (!cond, error(msg));
pcomp(p, q) = vectorsmall(#q, k, p[q[k]]);
pid(n) = vectorsmall(n, k, k);
porder(p) = {
  my(q = p, n = 1, e = pid(#p));
  while (q != e, q = pcomp(q, p); n++);
  n;
}

\\ T'_96 model
alph(g) = matdet(g) * g;
tmul(a, b) = [a[1] * if (a[2], alph(b[1]), b[1]) * if (a[2] && b[2], -1, 1), (a[2] + b[2]) % 2];
tfind(t, tl) = {
  for (k = 1, #tl, if (tl[k] == t, return(k)));
  error("element not found");
}

\\ BFS: try to extend generator images im[] to an isomorphism tl -> permutation group of size #tl.
\\ tl[1] must be the identity. Returns the vector of images or 0.
tryiso(im, tl, gl, deg) = {
  my(n = #tl, phi = vector(n), seen = vector(n), queue = List([1]), head = 1);
  phi[1] = pid(deg); seen[1] = 1;
  while (head <= #queue,
    my(t = queue[head]);
    head++;
    for (g = 1, #gl,
      my(u = tfind(tmul(tl[t], gl[g]), tl), img = pcomp(phi[t], im[g]));
      if (!seen[u],
        seen[u] = 1; phi[u] = img; listput(queue, u),
        if (phi[u] != img, return(0)))));
  if (#queue != n, return(0));
  if (#Set(Vec(phi)) != n, return(0));
  phi;
}

main() = {
  my(B31, P6_31, P3_31, P12, B12, s4, H4, P24a, B24a, s4a, H4a, E96, G, els,
     P16, nfE, r16, rb, beta, fixK, GLels, Tl, gens, ords, O2, O3, O4, found,
     KinT, isTw, isGL, ee, idT, gI);

  print("=== 1. The field E' ===");
  B31 = bnfinit(y^2 + 31, 1);
  P6_31 = polredbest(rnfequation(B31.nf, bnrclassfield(B31)[1]));
  P3_31 = polredbest(nfsubfields(P6_31, 3)[1][1]);
  P12 = polredbest(polcompositum(polcompositum(P3_31, x^2 + 31)[1], x^2 - 37)[1]);
  B12 = bnfinit(subst(P12, x, y), 1);
  s4 = subgrouplist(B12.clgp.cyc, [4]);
  H4 = bnrclassfield(B12, s4[1]);
  P24a = polredbest(rnfequation(B12.nf, H4[1]));
  B24a = bnfinit(subst(P24a, x, y), 1);
  chk(B24a.clgp.cyc == [12], "Cl(F'_24)");
  print("Cl(F'_24) = [12]: unique unramified C4-extension");
  s4a = subgrouplist(B24a.clgp.cyc, [4]);
  chk(#s4a == 1, "unique index-4 subgroup");
  H4a = bnrclassfield(B24a, s4a[1]);
  E96 = polredbest(rnfequation(B24a.nf, H4a[1]));
  chk(poldegree(E96) == 96 && nfdisc(E96) == 1147^48, "E' disc");
  G = galoisinit(E96);
  chk(G != 0, "E'/Q not Galois");
  els = G.group;
  chk(#els == 96, "order");
  print("E': degree 96, disc 1147^48, Galois over Q");

  print("\n=== 2. P16 splits in E' ===");
  P16 = x^16 - x^15 - 12*x^14 + 28*x^13 - 27*x^12 + 81*x^11 - 241*x^10 + 318*x^9
      - 79*x^8 - 257*x^7 + 289*x^6 - 88*x^5 - 46*x^4 + 56*x^3 - 28*x^2 + 8*x - 1;
  nfE = nfinit(subst(E96, x, y));
  r16 = nfroots(nfE, P16);
  chk(#r16 == 16, "P16 roots in E'");
  print("P16 has 16 roots in E'");
  my(rv = vector(16, k, nfalgtobasis(nfE, lift(r16[k]))), idp = pid(#els[1]), nmov);
  for (k = 1, 96,
    if (els[k] == idp, next);
    nmov = 0;
    for (r = 1, 16, if (nfgaloisapply(nfE, subst(galoispermtopol(G, els[k]), x, y), rv[r]) != rv[r], nmov = 1; break));
    chk(nmov, "a nontrivial automorphism fixes all roots of P16"));
  print("only the identity fixes all 16 roots, so the normal closure of E'_16 is E'");
  my(P32b = polcompositum(P16, x^2 + 31)[1]);
  chk(poldegree(P32b) == 32 && nfdisc(P32b) == 1147^16, "E'_32");
  chk(#nfroots(nfinit(subst(P32b, x, y)), x^2 + 1147) == 2, "sqrt(-1147) in E'_32");
  print("E'_32 = E'_16(sqrt(-31)) has disc 1147^16 and contains sqrt(-1147)");

  print("\n=== 3. Gal(E'/Q) = T'_96 ===");
  gI = Mod([1, 0; 0, 1], 3);
  GLels = List();
  forvec(v = vector(4, k, [0, 2]),
    my(g = Mod([v[1], v[2]; v[3], v[4]], 3));
    if (matdet(g) != 0, listput(GLels, g)));
  chk(#GLels == 48, "GL2(F3) order");
  idT = [gI, 0];
  Tl = concat([idT], select(t -> t != idT, vector(96, k, [GLels[(k - 1) % 48 + 1], (k - 1) \ 48])));
  gens = [[Mod([0, 1; 2, 0], 3), 0], [Mod([1, 0; 1, 1], 3), 0], [Mod([2, 0; 0, 1], 3), 0], [gI, 1]];
  ords = vector(96, k, porder(els[k]));
  O2 = select(k -> ords[k] == 2, [1..96]);
  O3 = select(k -> ords[k] == 3, [1..96]);
  O4 = select(k -> ords[k] == 4, [1..96]);
  print("orders in Gal(E'/Q): #2 = ", #O2, ", #3 = ", #O3, ", #4 = ", #O4);
  found = 0;
  for (a = 1, #O4, for (b = 1, #O3, for (c = 1, #O2, for (d = 1, #O4,
    my(im = [els[O4[a]], els[O3[b]], els[O2[c]], els[O4[d]]]);
    if (pcomp(pcomp(im[3], im[2]), im[3]) != pcomp(im[2], im[2]), next);
    my(phi = tryiso(im, Tl, gens, #els[1]));
    if (phi != 0, found = phi; break(4))))));
  chk(found != 0, "no isomorphism T'_96 -> Gal(E'/Q)");
  print("explicit isomorphism T'_96 -> Gal(E'/Q) found and checked");

  print("\n=== 4. Gal(E'/K') = GL2(F3) ===");
  rb = nfroots(nfE, x^2 + 1147);
  chk(#rb == 2, "sqrt(-1147) in E'");
  beta = nfalgtobasis(nfE, lift(rb[1]));
  fixK = vector(96, k, nfgaloisapply(nfE, subst(galoispermtopol(G, els[k]), x, y), beta) == beta);
  chk(sum(k = 1, 96, fixK[k]) == 48, "index 2");
  KinT = vector(96, t, my(pos = 0); for (k = 1, 96, if (els[k] == found[t], pos = k; break)); fixK[pos]);
  isTw = vector(96, t, matdet(Tl[t][1]) == Mod(-1, 3)^Tl[t][2]);
  isGL = vector(96, t, Tl[t][2] == 0);
  print("Gal(E'/K') is {(g,e): det g = (-1)^e}: ", KinT == isTw, "; is {(g,0)}: ", KinT == isGL);
  chk(KinT == isTw || KinT == isGL, "Gal(E'/K') is not of GL2 type");
  ee = (g -> if (matdet(g) == Mod(1, 3), 0, 1));
  for (a = 1, 48, for (b = 1, 48,
    my(g = GLels[a], h = GLels[b]);
    chk(tmul([g, ee(g)], [h, ee(h)]) == [g * h, ee(g * h)], "twisted embedding")));
  print("both candidate subgroups are isomorphic to GL2(F3), so Gal(E'/K') = GL2(F3)");
  print("ALL CHECKS PASSED!");
}

iferr(main(), e, print(e); quit(1));
quit(0);
