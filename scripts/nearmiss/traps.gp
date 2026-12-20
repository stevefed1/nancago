\p 1100
\\ 1. Poisson/theta: sum exp(-n^2/100) vs 10 sqrt(pi)
s = 1 + 2*suminf(n=1, exp(-n^2/100)); d = s - 10*sqrt(Pi);
print("theta: s - 10 sqrt(pi) = ", d*1., "  (log10 ", log(abs(d))/log(10), ")");
\\ 2. amplifier: cos(2 pi x) for x = e^(pi sqrt 163)
x = exp(Pi*sqrt(163)); print("1 - cos(2 pi x) = ", (1 - cos(2*Pi*x))*1.);
\\ 3. moonshine cascade
N = 640320^3 + 744; r1 = (N - x)*x; r2 = (r1 - 196884)*x; r3 = (r2 + 21493760)*x;
print("(N-x)x = ", r1*1., "\n((N-x)x-196884)x = ", r2*1., "\n(..+21493760)x = ", r3*1.);
\\ 4. exact rationals that look transcendental (Ramanujan / Eisenstein)
print("sum n^5/(e^(2 pi n)-1) - 1/504 = ", suminf(n=1, n^5/(exp(2*Pi*n)-1)) - 1/504);
print("sum n^13/(e^(2 pi n)-1) - 1/24 = ", suminf(n=1, n^13/(exp(2*Pi*n)-1)) - 1/24);
\\ 5. Gregory's series, 500000 terms: wrong digits at isolated places
\p 60
g = 4*sum(k=0, 499999, (-1.)^k/(2*k+1)); print("Gregory: ", g, "\npi:      ", Pi);
\\ 6. Euler's prime polynomial and 163
print("n^2+n+41 prime for n = 0..", my(n=0); while(isprime(n^2+n+41), n++); n-1);
