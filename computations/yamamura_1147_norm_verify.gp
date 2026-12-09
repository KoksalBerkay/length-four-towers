/*
 * Reproducible abelianbnf 1.0 verification for d_K = -1147 = (-31) * 37.
 * Run from the extracted abelianbnf 1.0 directory:
 *   gp -q --default breakloop=0 /path/to/computations/yamamura_1147_norm_verify.gp
 *
 * Verifies:
 *   1. K2 (degree 36, disc = 1147^18): Cl(K2) = [2, 2], abelianbnfcertify = 1 (unconditional).
 *   2. F  (degree 48, disc = 1147^24): Cl(F)  = [6],    abelianbnfcertify = 1 (unconditional).
 *   3. E  (degree 96, disc = 1147^48, Gal(E/Q) = SmallGroup(96, 193)):
 *      Cl(E) = [3] under Dedekind GRH (abelianbnfinit).
 */
read("abelianbnf.gp");

chk(cond, msg) = if (!cond, error(msg));

verify_1147_norm() = {
  my(B1147, H1, P1, B1, H2, P2, BK2, cK2,
     B31, P6_31, P3_31, P12, B12, s4, H4, P24a, P24b, comp, P48, BF, cF,
     B24a, s4a, H4a, E96, G, BE);

  print("=== 1. Second Hilbert class field K2 (degree 36) ===");
  B1147 = bnfinit(y^2 + 1147, 1);
  H1 = bnrclassfield(B1147);
  P1 = polredbest(rnfequation(B1147.nf, H1[1]));
  for (j = 2, #H1,
    P1 = polredbest(polcompositum(P1, polredbest(rnfequation(B1147.nf, H1[j])))[1]);
  );
  B1 = bnfinit(subst(P1, x, y), 1);
  chk(B1.clgp.cyc == [3] && bnfcertify(B1) == 1, "K1");
  H2 = bnrclassfield(B1);
  P2 = polredbest(rnfequation(B1.nf, H2[1]));
  chk(poldegree(P2) == 36 && nfdisc(P2) == 1147^18, "K2 disc");
  gettime();
  BK2 = abelianbnfinit(P2);
  chk(getcyc(BK2) == [2, 2], "Cl(K2)");
  print("Cl(K2) = ", getcyc(BK2), " (", gettime(), " ms)");
  cK2 = abelianbnfcertify(BK2);
  chk(cK2 == 1, "cert K2");
  print("abelianbnfcertify(K2) = 1 (", gettime(), " ms)");

  print("\n=== 2. Degree-48 S4-layer F ===");
  B31 = bnfinit(y^2 + 31, 1);
  P6_31 = polredbest(rnfequation(B31.nf, bnrclassfield(B31)[1]));
  P3_31 = polredbest(nfsubfields(P6_31, 3)[1][1]);
  P12 = polredbest(polcompositum(polcompositum(P3_31, x^2 + 31)[1], x^2 - 37)[1]);
  B12 = bnfinit(subst(P12, x, y), 1);
  s4 = subgrouplist(B12.clgp.cyc, [4]);
  H4 = bnrclassfield(B12, s4[1]);
  P24a = polredbest(rnfequation(B12.nf, H4[1]));
  P24b = polredbest(rnfequation(B12.nf, H4[2]));
  comp = polcompositum(P24a, P24b);
  P48 = 0;
  for (k = 1, #comp, if (poldegree(comp[k]) == 48, P48 = polredbest(comp[k]); break));
  chk(poldegree(P48) == 48 && nfdisc(P48) == 1147^24, "F disc");
  gettime();
  BF = abelianbnfinit(P48);
  chk(getcyc(BF) == [6], "Cl(F)");
  print("Cl(F) = ", getcyc(BF), " (", gettime(), " ms)");
  cF = abelianbnfcertify(BF);
  chk(cF == 1, "cert F");
  print("abelianbnfcertify(F) = 1 (", gettime(), " ms)");

  print("\n=== 3. Degree-96 GL2(F3)-layer E ===");
  B24a = bnfinit(subst(P24a, x, y), 1);
  s4a = subgrouplist(B24a.clgp.cyc, [4]);
  H4a = bnrclassfield(B24a, s4a[1]);
  E96 = polredbest(rnfequation(B24a.nf, H4a[1]));
  chk(poldegree(E96) == 96 && nfdisc(E96) == 1147^48, "E disc");
  G = galoisinit(E96);
  chk(G != 0 && galoisidentify(G) == [96, 193], "Gal(E/Q)");
  print("E: deg 96, disc = 1147^48, Gal(E/Q) = SmallGroup(96, 193)");
  gettime();
  BE = abelianbnfinit(E96);
  chk(getcyc(BE) == [3], "Cl(E) GRH");
  print("Cl(E) [GRH] = ", getcyc(BE), " (", gettime(), " ms)");
  print("ALL CHECKS PASSED!");
};

iferr(verify_1147_norm(), e, print(e); quit(1));
quit(0);
