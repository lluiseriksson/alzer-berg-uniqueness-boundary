import AlzerBerg.BernsteinCore

namespace AlzerBerg

/-- Constructive exact rational number represented as a reduced pair `(num, den)` with `den > 0`. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

namespace QRat

def norm (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  let g := Nat.gcd n.natAbs d
  if hg : 0 < g then
    { num := n / (g : Int)
      den := d / g
      den_pos := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right n.natAbs d)) hg }
  else
    { num := n, den := d, den_pos := hd }

def ofInt (n : Int) : QRat := ⟨n, 1, Nat.zero_lt_one⟩

def make (n : Int) (d : Nat) (hd : 0 < d := by decide) : QRat := norm n d hd

def add (x y : QRat) : QRat :=
  norm (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den)
    (Nat.mul_pos x.den_pos y.den_pos)

def neg (x : QRat) : QRat := ⟨-x.num, x.den, x.den_pos⟩

def sub (x y : QRat) : QRat := add x (neg y)

def mul (x y : QRat) : QRat :=
  norm (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)

def divNat (x : QRat) (k : Nat) (hk : 0 < k) : QRat :=
  norm x.num (x.den * k) (Nat.mul_pos x.den_pos hk)

def invPos (x : QRat) (hx : 0 < x.num) : QRat :=
  let nNat := x.num.toNat
  have hn : 0 < nNat := by omega
  norm (x.den : Int) nNat hn

def ltBool (x y : QRat) : Bool :=
  decide (x.num * (y.den : Int) < y.num * (x.den : Int))

end QRat

/-- Structural helper computing `sum_{k=0}^{m-1} q_k * (a*(m-k)/(m-k+1) + c)` from reversed `[q_{m-1}, ..., q_0]`. -/
def qStepSum (a c : QRat) : Nat → List QRat → QRat
  | _, [] => QRat.ofInt 0
  | r, qk :: rest =>
    let rat := QRat.make (r : Int) (r + 1) (Nat.succ_pos r)
    let term := QRat.mul qk (QRat.add (QRat.mul a rat) c)
    QRat.add term (qStepSum a c (r + 1) rest)

/-- Build reversed list `[q_m, q_{m-1}, ..., q_0]` structurally. -/
def buildQRev (a c : QRat) : Nat → List QRat
  | 0 => [QRat.ofInt 1]
  | m + 1 =>
    let prev := buildQRev a c m
    let s := qStepSum a c 1 prev
    QRat.divNat s (m + 1) (Nat.succ_pos m) :: prev

/-- Compute `[q_1, q_2, ..., q_{N+1}]` in ascending index order. -/
def computeQTail (a c : QRat) (N : Nat) : List QRat :=
  (buildQRev a c (N + 1)).reverse.drop 1

/-- Compute `D^{(n)}(0) = sum_{j=0}^n (-1)^j C(n, j) q_{j+1}` from `qs = [q_1, q_2, ...]`. -/
def d0AtAux (n : Nat) : Nat → Nat → List QRat → QRat
  | _, _, [] => QRat.ofInt 0
  | j, binom, qj1 :: rest =>
    let term := QRat.mul (QRat.ofInt (binom : Int)) qj1
    let signedTerm := if j % 2 == 1 then QRat.neg term else term
    if j < n then
      let nextBinom := binom * (n - j) / (j + 1)
      QRat.add signedTerm (d0AtAux n (j + 1) nextBinom rest)
    else
      signedTerm

/-- Structural evaluator of `S_N(a, c, t) = sum_{n=0}^N D^{(n)}(0) * t^n / n!`,
returning `(S_N, t^N, N!)`. -/
def evalTaylorAux (qs : List QRat) (t : QRat) :
    Nat → Nat → QRat → (f : Nat) → (0 < f) → QRat → QRat × QRat × { f : Nat // 0 < f }
  | 0, n, tpow, fact, hfact, acc =>
    let dn := d0AtAux n 0 1 qs
    let term := QRat.divNat (QRat.mul dn tpow) fact hfact
    (QRat.add acc term, tpow, ⟨fact, hfact⟩)
  | rem + 1, n, tpow, fact, hfact, acc =>
    let dn := d0AtAux n 0 1 qs
    let term := QRat.divNat (QRat.mul dn tpow) fact hfact
    let acc' := QRat.add acc term
    let n1 := n + 1
    evalTaylorAux qs t rem n1 (QRat.mul tpow t) (fact * n1) (Nat.mul_pos hfact (Nat.succ_pos n)) acc'

/-- Exact rational upper bound `S_N(a, c, t) + tail_N(a, c, t)` for `D_{a,c}(t)`
using `|R_N(t)| <= (1/(3*(N+2-a-c))) * (t^{N+1}/(N+1)!) / (1 - t/(N+2))`.
Returns `true` iff `S_N + tail_N < 0`. -/
def checkTaylorWitnessNeg (a c t : QRat) (N : Nat) : Bool :=
  let qs := computeQTail a c N
  let (sN, tpowN, ⟨factN, hfactN⟩) := evalTaylorAux qs t N 0 (QRat.ofInt 1) 1 Nat.zero_lt_one (QRat.ofInt 0)
  let y := QRat.divNat t (N + 2) (Nat.succ_pos (N + 1))
  let oneMinusY := QRat.sub (QRat.ofInt 1) y
  let denomAC := QRat.sub (QRat.ofInt ((N + 2 : Nat) : Int)) (QRat.add a c)
  if h1 : 0 < oneMinusY.num then
    if h2 : 0 < denomAC.num then
      let tNext := QRat.mul tpowN t
      let fNext := factN * (N + 1)
      have hfNext : 0 < fNext := Nat.mul_pos hfactN (Nat.succ_pos N)
      let tail1 := QRat.divNat tNext fNext hfNext
      let tail2 := QRat.mul (QRat.make 1 3) (QRat.mul (QRat.invPos denomAC h2) (QRat.mul tail1 (QRat.invPos oneMinusY h1)))
      let upper := QRat.add sN tail2
      QRat.ltBool upper (QRat.ofInt 0)
    else false
  else false

/-- Exact `D'''(a, c)` rational polynomial evaluator for cross-checking Bernstein grids. -/
def d3Rat (a c : QRat) : QRat :=
  let a2 := QRat.mul a a
  let a3 := QRat.mul a2 a
  let a4 := QRat.mul a3 a
  let c2 := QRat.mul c c
  let c3 := QRat.mul c2 c
  let c4 := QRat.mul c3 c
  let t (k : Int) (x : QRat) := QRat.mul (QRat.ofInt k) x
  let poly :=
    QRat.add (t 15 a4) <|
    QRat.add (t 120 (QRat.mul a3 c)) <|
    QRat.add (t (-120) a3) <|
    QRat.add (t 360 (QRat.mul a2 c2)) <|
    QRat.add (t (-840) (QRat.mul a2 c)) <|
    QRat.add (t 320 a2) <|
    QRat.add (t 480 (QRat.mul a c3)) <|
    QRat.add (t (-1920) (QRat.mul a c2)) <|
    QRat.add (t 1920 (QRat.mul a c)) <|
    QRat.add (t (-288) a) <|
    QRat.add (t 240 c4) <|
    QRat.add (t (-1440) c3) <|
    QRat.add (t 2640 c2) (t (-1440) c)
  QRat.divNat (QRat.neg poly) 5760 (by decide)

/-- Purely structural checker that `bern4_2d_eval B p q 4 / (den * 4^8) == d3Rat(...)`
at all 25 nodes `(p, q) in {0..4}^2` (uniquely identifying degree-(4,4) bivariate polynomials). -/
def checkBernsteinGridMatch (B : Nat → Nat → Int) (den : Nat) (hden : 0 < den)
    (a0 a1 c0 c1 : QRat) : Bool :=
  let da := QRat.sub a1 a0
  let dc := QRat.sub c1 c0
  let scale : Nat := den * 65536
  have hscale : 0 < scale := Nat.mul_pos hden (by decide)
  let nodes : List Nat := [0, 1, 2, 3, 4]
  nodes.all fun p =>
    nodes.all fun q =>
      let u := QRat.make (p : Int) 4
      let v := QRat.make (q : Int) 4
      let aval := QRat.add a0 (QRat.mul da u)
      let cval := QRat.add c0 (QRat.mul dc v)
      let lhs := QRat.make (bern4_2d_eval B (p : Int) (q : Int) 4) scale hscale
      let rhs := d3Rat aval cval
      lhs == rhs

/-- Structural helper for `sum_{k=0}^{rem} a0^k / k!`. -/
def expPartialAux (a0 : QRat) : Nat → Nat → QRat → (f : Nat) → (0 < f) → QRat → QRat
  | 0, _, powA, fact, hfact, acc => QRat.add acc (QRat.divNat powA fact hfact)
  | rem + 1, k, powA, fact, hfact, acc =>
    let acc' := QRat.add acc (QRat.divNat powA fact hfact)
    expPartialAux a0 rem (k + 1) (QRat.mul powA a0) (fact * (k + 1)) (Nat.mul_pos hfact (Nat.succ_pos k)) acc'

/-- Compute exact `l3_rat` from scratch (`e_lo = sum_{k=0}^{14} a0^k / k!`) and verify `l3_rat < M`. -/
def checkL3RatBound (a0 a1 c1 rUp M : QRat) : Bool :=
  let eLo := expPartialAux a0 14 0 (QRat.ofInt 1) 1 Nat.zero_lt_one (QRat.ofInt 0)
  let smax := QRat.add a1 c1
  let d4 := QRat.sub (QRat.ofInt 4) smax
  let d5 := QRat.sub (QRat.ofInt 5) smax
  let dProd := QRat.mul d4 d5
  if h1 : 0 < eLo.num then
    if h2 : 0 < dProd.num then
      let l3 := QRat.mul a0 (QRat.mul (QRat.invPos eLo h1) (QRat.mul rUp (QRat.invPos dProd h2)))
      QRat.ltBool l3 M
    else false
  else false

-- Kernel-checked Bernstein-to-D'''(0) exact polynomial match on all 25 interpolation nodes per box:

/-- Box 1 exact Bernstein matrix equals `D'''(0)` at all 25 degree-(4,4) interpolation nodes. -/
theorem box1_bernstein_matches_d3 :
    checkBernsteinGridMatch box1B 21600000000 (by decide)
      (QRat.make 49 25) (QRat.make 23 10) (QRat.ofInt 0) (QRat.make 3 25) = true := by decide

/-- Box 2 exact Bernstein matrix equals `D'''(0)` at all 25 degree-(4,4) interpolation nodes. -/
theorem box2_bernstein_matches_d3 :
    checkBernsteinGridMatch box2B 115200000000 (by decide)
      (QRat.make 191 100) (QRat.make 43 20) (QRat.make 3 25) (QRat.make 6 25) = true := by decide

/-- Box 3 exact Bernstein matrix equals `D'''(0)` at all 25 degree-(4,4) interpolation nodes. -/
theorem box3_bernstein_matches_d3 :
    checkBernsteinGridMatch box3B 2700000000 (by decide)
      (QRat.make 47 25) (QRat.make 49 25) (QRat.make 6 25) (QRat.make 3 10) = true := by decide

-- Kernel-checked from-scratch l3_rat < M_k bounds for all 3 Regime III boxes:

/-- Box 1: from-scratch `l3_rat < 1643/1000000`. -/
theorem box1_l3_from_scratch :
    checkL3RatBound (QRat.make 49 25) (QRat.make 23 10) (QRat.make 3 25)
      (QRat.make 145 10000) (QRat.make 1643 1000000) = true := by decide

/-- Box 2: from-scratch `l3_rat < 1261/1000000`. -/
theorem box2_l3_from_scratch :
    checkL3RatBound (QRat.make 191 100) (QRat.make 43 20) (QRat.make 6 25)
      (QRat.make 141 10000) (QRat.make 1261 1000000) = true := by decide

/-- Box 3: from-scratch `l3_rat < 193/200000`. -/
theorem box3_l3_from_scratch :
    checkL3RatBound (QRat.make 47 25) (QRat.make 49 25) (QRat.make 3 10)
      (QRat.make 65 10000) (QRat.make 193 200000) = true := by decide

-- Kernel-checked exact Taylor-series certificates for ALL 6 staircase witnesses (N = 24):
set_option maxRecDepth 20000 in
/-- Witness 1 (`c = 0`, `a = 23/10`, `t = 527/100`): `D_{a,c}(t) < 0` certified via `S_24 + tail_24 < 0`. -/
theorem witness_1_neg :
    checkTaylorWitnessNeg (QRat.make 23 10) (QRat.ofInt 0) (QRat.make 527 100) 24 = true := by decide

set_option maxRecDepth 20000 in
/-- Witness 2 (`c = 3/25`, `a = 43/20`, `t = 513/100`): `D_{a,c}(t) < 0` certified via `S_24 + tail_24 < 0`. -/
theorem witness_2_neg :
    checkTaylorWitnessNeg (QRat.make 43 20) (QRat.make 3 25) (QRat.make 513 100) 24 = true := by decide

set_option maxRecDepth 20000 in
/-- Witness 3 (`c = 6/25`, `a = 49/25`, `t = 128/25`): `D_{a,c}(t) < 0` certified via `S_24 + tail_24 < 0`. -/
theorem witness_3_neg :
    checkTaylorWitnessNeg (QRat.make 49 25) (QRat.make 6 25) (QRat.make 128 25) 24 = true := by decide

set_option maxRecDepth 20000 in
/-- Witness 4 (`c = 3/10`, `a = 46/25`, `t = 129/25`): `D_{a,c}(t) < 0` certified via `S_24 + tail_24 < 0`. -/
theorem witness_4_neg :
    checkTaylorWitnessNeg (QRat.make 46 25) (QRat.make 3 10) (QRat.make 129 25) 24 = true := by decide

set_option maxRecDepth 20000 in
/-- Witness 5 (`c = 9/25`, `a = 173/100`, `t = 261/50`): `D_{a,c}(t) < 0` certified via `S_24 + tail_24 < 0`. -/
theorem witness_5_neg :
    checkTaylorWitnessNeg (QRat.make 173 100) (QRat.make 9 25) (QRat.make 261 50) 24 = true := by decide

set_option maxRecDepth 20000 in
/-- Witness 6 (`c = 1/2`, `a = 3/2`, `t = 271/50`): `D_{a,c}(t) < 0` certified via `S_24 + tail_24 < 0`. -/
theorem witness_6_neg :
    checkTaylorWitnessNeg (QRat.make 3 2) (QRat.make 1 2) (QRat.make 271 50) 24 = true := by decide

set_option maxRecDepth 20000 in
/-- Adversarial negative control: admissible `(a = 229/100, c = 0)` MUST NOT certify `D(527/100) < 0`. -/
theorem witness_negative_control_admissible :
    checkTaylorWitnessNeg (QRat.make 229 100) (QRat.ofInt 0) (QRat.make 527 100) 24 = false := by decide

end AlzerBerg
