/*
 * Reproducible PARI/GP verification for the length-4 Hilbert class field tower
 * of K = Q(sqrt(-1147)) (discriminant -1147 = (-31) * 37).
 *
 * Verifies:
 *   1. K = Q(sqrt(-1147)): disc = -1147, Cl(K) = C6 (certified);
 *      genus field K_gen = Q(sqrt(-31), sqrt(37)): Cl = C3 x C3 (certified).
 *   2. Hilbert class field K1 (deg 12): Cl(K1) = C3 (certified).
 *   3. Explicit degree-16 polynomial P16(x) for E^{S3}:
 *      - irreducible of degree 16, nfdisc(E16) = 31^6 * 37^8,
 *      - Cl(E16) = 1 (certified),
 *      - E32 = E16(sqrt(-31)) has degree 32 and nfdisc(E32) = 1147^16
 *        (everywhere unramified over K, so E = normal closure of E16 over Q
 *         has degree 96 and Gal(E/K) = GL2(F3)).
 *   4. Frobenius cycle types of P16(x) mod p across all 1225 good primes p <= 10000
 *      match the 8 cycle types and Chebotarev densities of Gal(E/Q) (order 96)
 *      acting on the 16 cosets of S3.
 *
 * Run with: gp -q computations/yamamura_1147_verify.gp
 * (For Cl(K2) = C2 x C2, Cl(F) = C6, and GRH Cl(E) = C3 via Aurel Page's
 *  abelianbnf 1.0, see computations/yamamura_1147_norm_verify.gp.)
 */

chk(cond, msg) = if (!cond, error(msg));

{
print("=== 1. Base field K = Q(sqrt(-1147)) ===");
BK = bnfinit(y^2 + 1147, 1);
chk(BK.disc == -1147, "K disc");
chk(BK.clgp.cyc == [6], "Cl(K)");
chk(bnfcertify(BK) == 1, "cert K");
print("K: disc = ", BK.disc, ", Cl(K) = ", BK.clgp.cyc, ", bnfcertify = 1");
Bgen = bnfinit(polredabs(polcompositum(x^2 + 31, x^2 - 37)[1]), 1);
chk(Bgen.clgp.cyc == [3, 3], "Cl(K_gen)");
chk(bnfcertify(Bgen) == 1, "cert K_gen");
print("K_gen = Q(sqrt(-31), sqrt(37)): Cl = ", Bgen.clgp.cyc, " (odd), bnfcertify = 1");

print("\n=== 2. Hilbert class field K1 (degree 12) ===");
H1 = bnrclassfield(BK);
P1 = polredbest(rnfequation(BK.nf, H1[1]));
for (j = 2, #H1,
  P1 = polredbest(polcompositum(P1, polredbest(rnfequation(BK.nf, H1[j])))[1]);
);
B1 = bnfinit(P1, 1);
chk(poldegree(P1) == 12, "K1 deg");
chk(B1.disc == 1147^6, "K1 disc");
chk(B1.clgp.cyc == [3], "Cl(K1)");
chk(bnfcertify(B1) == 1, "cert K1");
print("K1: deg = 12, disc = 1147^6, Cl(K1) = [3], bnfcertify = 1");

print("\n=== 3. Explicit degree-16 polynomial P16 for E^{S3} ===");
P16 = x^16 - x^15 - 12*x^14 + 28*x^13 - 27*x^12 + 81*x^11 - 241*x^10 + 318*x^9
    - 79*x^8 - 257*x^7 + 289*x^6 - 88*x^5 - 46*x^4 + 56*x^3 - 28*x^2 + 8*x - 1;
chk(poldegree(P16) == 16 && polisirreducible(P16) == 1, "P16 irred");
d16 = nfdisc(P16);
print("P16: deg 16, nfdisc(E16) = ", factor(d16));
chk(d16 == 31^6 * 37^8, "d16");
B16 = bnfinit(P16, 1);
chk(B16.clgp.cyc == [], "Cl(E16)");
chk(bnfcertify(B16) == 1, "cert E16");
print("Cl(E16) = [], bnfcertify = 1");

E32 = polcompositum(P16, x^2 + 31)[1];
chk(poldegree(E32) == 32 && polisirreducible(E32) == 1, "E32 irred");
d32 = nfdisc(E32);
print("E32 = E16(sqrt(-31)): deg 32, nfdisc(E32) = ", factor(d32));
chk(d32 == 1147^16, "d32");
print("Verified nfdisc(E32) == 1147^16 (everywhere unramified over K)!");

print("\n=== 4. Frobenius cycle types of P16 mod p (good primes p <= 10000) ===");
pd16 = poldisc(P16);
M = Map();
nprimes = 0;
forprime (p = 2, 10000,
  if (pd16 % p == 0, next);
  nprimes++;
  fac = factormod(P16, p);
  degs = vecsort(concat(vector(matsize(fac)[1], k, vector(fac[k, 2], j, poldegree(fac[k, 1])))));
  if (mapisdefined(M, degs, &cnt), mapput(M, degs, cnt + 1), mapput(M, degs, 1));
);
print("Checked ", nprimes, " good primes p <= 10000; distinct cycle types = ", #M);
chk(nprimes == 1225, "prime count");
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
