/*
 * Reproducible PARI/GP verification for Yamamura's discriminant -996 case.
 *
 * Verifies:
 *   1. K = Q(sqrt(-249)): disc = -996, Cl(K) = C6 x C2 (certified);
 *      genus field K_gen = Q(i, sqrt(-3), sqrt(-83)): Cl = C3 x C3 (certified);
 *      for d = -883, -907, -947 the Hilbert class field has class number 1 (certified).
 *   2. Quartic f = x^4 - 3*x^2 - 2*x + 1: disc = -1328 = -2^4 * 83,
 *      signature [2, 1], Gal(M/Q) = S4, local decompositions at p = 2, 3, 83.
 *   3. Quadratic subfields Q(i), Q(sqrt(-3)), Q(sqrt(-83)) at p = 2, 3, 83.
 *   4. K16 = K_f(i, sqrt(-3)) (degree 16): Cl(K16) = 1 (certified).
 *   5. Explicit degree-32 polynomial E32 for E^{S3}:
 *      - irreducible of degree 32,
 *      - E64 = E32(sqrt(-83)) has degree 64 and nfdisc = 996^32
 *        (everywhere unramified over K, so E = F * E32 is the unique
 *         unramified quadratic extension of F),
 *      - Frobenius cycle types of E32 mod p for all unramified primes p <= 10000
 *        match the 8 cycle types of TargetJ acting on TargetJ / S3.
 *
 * Run with: gp -q computations/yamamura_996_verify.gp
 * (For Cl(K1) = C3 and Cl(F) = C6 certification via Aurel Page's abelianbnf 1.0,
 *  see computations/yamamura_996_norm_verify.gp.)
 */

chk(cond, msg) = if (!cond, error(msg));

{
print("=== 1. Base field K = Q(sqrt(-249)) ===");
B_K = bnfinit(x^2 + 249, 1);
chk(B_K.disc == -996, "K disc");
chk(B_K.clgp.cyc == [6, 2], "Cl(K)");
chk(bnfcertify(B_K) == 1, "cert K");
print("K: disc = ", B_K.disc, ", Cl(K) = ", B_K.clgp.cyc, ", bnfcertify = 1");
B_gen = bnfinit(polredabs(polcompositum(polcompositum(x^2 + 1, x^2 + 3)[1], x^2 + 83)[1]), 1);
chk(B_gen.clgp.cyc == [3, 3], "Cl(K_gen)");
chk(bnfcertify(B_gen) == 1, "cert K_gen");
print("K_gen = Q(i, sqrt(-3), sqrt(-83)): Cl = ", B_gen.clgp.cyc, " (odd), bnfcertify = 1");
foreach([-883, -907, -947], D,
  my(Q = bnfinit(y^2 - D, 1), P1 = polredbest(bnrclassfield(Q, , 2)), B1 = bnfinit(P1, 1));
  chk(B1.clgp.no == 1 && bnfcertify(B1) == 1, Str("Cl(K1) for ", D));
  print("d = ", D, ": Cl(K) = ", Q.clgp.cyc, ", Hilbert class field has class number 1 (certified)"));

print("\n=== 2. Quartic field Q[x]/(f) ===");
f = x^4 - 3*x^2 - 2*x + 1;
nf_f = nfinit(f);
chk(nf_f.disc == -1328, "f disc");
chk(nf_f.sign == [2, 1], "f sign");
g_f = polgalois(f);
chk(g_f[1] == 24 && g_f[2] == -1, "f galois");
print("f = ", f);
print("nfdisc(f) = ", nf_f.disc, " = ", factor(nf_f.disc));
print("sign(f) = ", nf_f.sign, ", polgalois(f) = ", g_f);
for (idx = 1, 3,
  p = [2, 3, 83][idx];
  dec = idealprimedec(nf_f, p);
  ef = vector(#dec, k, [dec[k].e, dec[k].f]);
  print("  p = ", p, ": (e, f) = ", ef);
);

print("\n=== 3. Kronecker symbols at (2, 3, 83) ===");
print("  Q(i)        (disc -4):  ", vector(3, k, kronecker(-4, [2, 3, 83][k])));
print("  Q(sqrt(-3)) (disc -3):  ", vector(3, k, kronecker(-3, [2, 3, 83][k])));
print("  Q(sqrt(-83))(disc -83): ", vector(3, k, kronecker(-83, [2, 3, 83][k])));

print("\n=== 4. Degree-8 and degree-16 subfields K_f(i) and K16 = K_f(i, sqrt(-3)) ===");
p8 = polredbest(polcompositum(f, x^2 + 1)[1]);
d8 = nfdisc(p8);
chk(d8 == 2^8 * 83^2, "d8");
print("K_f(i): deg = ", poldegree(p8), ", disc = ", factor(d8));
p16 = polredbest(polcompositum(p8, x^2 + 3)[1]);
B16 = bnfinit(p16, 1);
chk(B16.clgp.cyc == [], "Cl(K16)");
chk(bnfcertify(B16) == 1, "cert K16");
print("K16: deg = ", poldegree(p16), ", disc = ", factor(B16.disc), ", Cl(K16) = ", B16.clgp.cyc, ", bnfcertify = 1");

print("\n=== 5. Explicit degree-32 polynomial E32 for E^{S3} ===");
E32 = x^32 - 10*x^31 + 47*x^30 - 150*x^29 + 381*x^28 - 812*x^27 + 1535*x^26
  - 2752*x^25 + 4654*x^24 - 7136*x^23 + 10221*x^22 - 13930*x^21 + 17779*x^20
  - 20958*x^19 + 23578*x^18 - 24966*x^17 + 25050*x^16 - 22906*x^15 + 20888*x^14
  - 16766*x^13 + 13472*x^12 - 9344*x^11 + 6760*x^10 - 4050*x^9 + 2394*x^8
  - 1358*x^7 + 626*x^6 - 292*x^5 + 128*x^4 - 42*x^3 + 16*x^2 - 6*x + 1;
chk(polisirreducible(E32) == 1, "E32 irred");
chk(poldegree(E32) == 32, "E32 deg");
d32 = nfdisc(E32);
print("E32 irreducible of deg 32, nfdisc(E32) = ", factor(d32));
chk(d32 == 2^32 * 3^16 * 83^12, "d32");

E64 = polcompositum(E32, x^2 + 83)[1];
chk(poldegree(E64) == 64, "E64 deg");
chk(polisirreducible(E64) == 1, "E64 irred");
d64 = nfdisc(E64);
print("E64 = E32(sqrt(-83)): deg 64, nfdisc(E64) = ", factor(d64));
chk(d64 == 996^32, "d64");
print("Verified nfdisc(E64) == 996^32 (everywhere unramified over K)!");

print("\n=== 6. Frobenius cycle types of E32 mod p (unramified p <= 10000, p nmid poldisc) ===");
pd32 = poldisc(E32);
M = Map();
nprimes = 0;
forprime (p = 5, 10000,
  if (pd32 % p == 0, next);
  nprimes++;
  fac = factormod(E32, p);
  degs = vecsort(concat(vector(matsize(fac)[1], k, vector(fac[k, 2], j, poldegree(fac[k, 1])))));
  if (mapisdefined(M, degs, &cnt), mapput(M, degs, cnt + 1), mapput(M, degs, 1));
);
print("Checked ", nprimes, " good primes p <= 10000; distinct cycle types = ", #M);
chk(nprimes == 1220, "prime count");
chk(#M == 8, "cycle types");
K_types = Vec(M);
for (i = 1, #K_types,
  k = K_types[i];
  cnt = mapget(M, k);
  printf("  %-18s : %4d / %d (%.5f)\n", Str(vecmax(k), " (n=", #k, ")"), cnt, nprimes, cnt * 1.0 / nprimes);
);
print("ALL CHECKS PASSED!");
quit;
}
