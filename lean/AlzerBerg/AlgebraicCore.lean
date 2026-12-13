namespace AlzerBerg

/-- Cleared-denominator polynomial numerator of `48 * d^3 * D''_{a/d, c/d}(0)`. -/
def d2Num (a c d : Int) : Int :=
  a * a * a + 6 * a * a * c - 4 * a * a * d + 12 * a * c * c
  - 20 * a * c * d + 4 * a * d * d + 8 * c * c * c - 24 * c * c * d + 16 * c * d * d

/-- Exact factored form `(a + 2c - 2d) * ((a + 2c - d)^2 - d^2 - 4*c*d)`. -/
def d2Factored (a c d : Int) : Int :=
  (a + 2 * c - 2 * d) * ((a + 2 * c - d) * (a + 2 * c - d) - d * d - 4 * c * d)

/-- Helper lemma: product of a nonnegative and a nonpositive integer is nonpositive. -/
theorem int_mul_nonpos_of_nonneg_of_nonpos {x y : Int} (hx : 0 ≤ x) (hy : y ≤ 0) :
    x * y ≤ 0 := by
  have hy' : 0 ≤ -y := by omega
  have h := Int.mul_nonneg hx hy'
  rw [Int.mul_neg] at h
  omega

/-- Helper lemma: product of a positive and a negative integer is strictly negative. -/
theorem int_mul_neg_of_pos_of_neg {x y : Int} (hx : 0 < x) (hy : y < 0) :
    x * y < 0 := by
  have hy' : 0 < -y := by omega
  have h := Int.mul_pos hx hy'
  rw [Int.mul_neg] at h
  omega

/-- Exact homogenized algebraic factorization of `D''_{a/d, c/d}(0)` for all integers `a, c, d`. -/
theorem d2Num_eq_factored (a c d : Int) : d2Num a c d = d2Factored a c d := by
  unfold d2Num d2Factored
  have h1 : (a + 2 * c - d) * (a + 2 * c - d) - d * d - 4 * c * d
      = a * a + 4 * a * c - 2 * a * d + 4 * c * c - 8 * c * d := by
    have t1 : a * (2 * c) = 2 * (a * c) := by ac_rfl
    have t2 : 2 * c * a = 2 * (a * c) := by ac_rfl
    have t3 : 2 * c * (2 * c) = 4 * (c * c) := by
      have : 2 * c * (2 * c) = (2 * 2) * (c * c) := by ac_rfl
      omega
    have t4 : d * a = a * d := by ac_rfl
    have t5 : d * (2 * c) = 2 * (c * d) := by ac_rfl
    have t6 : 2 * c * d = 2 * (c * d) := by ac_rfl
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [t1, t2, t3, t4, t5, t6]
    have u1 : 4 * a * c = 4 * (a * c) := by ac_rfl
    have u2 : 2 * a * d = 2 * (a * d) := by ac_rfl
    have u3 : 4 * c * c = 4 * (c * c) := by ac_rfl
    have u4 : 8 * c * d = 8 * (c * d) := by ac_rfl
    have u5 : 4 * c * d = 4 * (c * d) := by ac_rfl
    rw [u1, u2, u3, u4, u5]
    omega
  rw [h1]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have m1 : a * a * a = a * (a * a) := by ac_rfl
  have m2 : 6 * a * a * c = 6 * (a * (a * c)) := by ac_rfl
  have m3 : 4 * a * a * d = 4 * (a * (a * d)) := by ac_rfl
  have m4 : 12 * a * c * c = 12 * (a * (c * c)) := by ac_rfl
  have m5 : 20 * a * c * d = 20 * (a * (c * d)) := by ac_rfl
  have m6 : 4 * a * d * d = 4 * (a * (d * d)) := by ac_rfl
  have m7 : 8 * c * c * c = 8 * (c * (c * c)) := by ac_rfl
  have m8 : 24 * c * c * d = 24 * (c * (c * d)) := by ac_rfl
  have m9 : 16 * c * d * d = 16 * (c * (d * d)) := by ac_rfl
  have r1 : 2 * c * (a * a) = 2 * (a * (a * c)) := by ac_rfl
  have r2 : 2 * d * (a * a) = 2 * (a * (a * d)) := by ac_rfl
  have r3 : a * (4 * a * c) = 4 * (a * (a * c)) := by ac_rfl
  have r4 : 2 * c * (4 * a * c) = 8 * (a * (c * c)) := by
    have : 2 * c * (4 * a * c) = (2 * 4) * (a * (c * c)) := by ac_rfl
    omega
  have r5 : 2 * d * (4 * a * c) = 8 * (a * (c * d)) := by
    have : 2 * d * (4 * a * c) = (2 * 4) * (a * (c * d)) := by ac_rfl
    omega
  have r6 : a * (2 * a * d) = 2 * (a * (a * d)) := by ac_rfl
  have r7 : 2 * c * (2 * a * d) = 4 * (a * (c * d)) := by
    have : 2 * c * (2 * a * d) = (2 * 2) * (a * (c * d)) := by ac_rfl
    omega
  have r8 : 2 * d * (2 * a * d) = 4 * (a * (d * d)) := by
    have : 2 * d * (2 * a * d) = (2 * 2) * (a * (d * d)) := by ac_rfl
    omega
  have r9 : a * (4 * c * c) = 4 * (a * (c * c)) := by ac_rfl
  have r10 : 2 * c * (4 * c * c) = 8 * (c * (c * c)) := by
    have : 2 * c * (4 * c * c) = (2 * 4) * (c * (c * c)) := by ac_rfl
    omega
  have r11 : 2 * d * (4 * c * c) = 8 * (c * (c * d)) := by
    have : 2 * d * (4 * c * c) = (2 * 4) * (c * (c * d)) := by ac_rfl
    omega
  have r12 : a * (8 * c * d) = 8 * (a * (c * d)) := by ac_rfl
  have r13 : 2 * c * (8 * c * d) = 16 * (c * (c * d)) := by
    have : 2 * c * (8 * c * d) = (2 * 8) * (c * (c * d)) := by ac_rfl
    omega
  have r14 : 2 * d * (8 * c * d) = 16 * (c * (d * d)) := by
    have : 2 * d * (8 * c * d) = (2 * 8) * (c * (d * d)) := by ac_rfl
    omega
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
  omega

/-- Regime II sign theorem: whenever `a + c > 2*d`, `c >= 0`, and
`(a + 2c - d)^2 <= d^2 + 4*c*d`, we have `d2Num a c d <= 0`. -/
theorem regime_II_d2_nonpos (a c d : Int)
    (h_sum : 2 * d < a + c) (hc : 0 ≤ c)
    (h_bound : (a + 2 * c - d) * (a + 2 * c - d) ≤ d * d + 4 * c * d) :
    d2Num a c d ≤ 0 := by
  rw [d2Num_eq_factored]
  unfold d2Factored
  have hf1 : 0 ≤ a + 2 * c - 2 * d := by omega
  have hf2 : (a + 2 * c - d) * (a + 2 * c - d) - d * d - 4 * c * d ≤ 0 := by omega
  exact int_mul_nonpos_of_nonneg_of_nonpos hf1 hf2

/-- Strict Regime II sign theorem: strict inequality `(a + 2c - d)^2 < d^2 + 4*c*d`
implies `d2Num a c d < 0`. -/
theorem regime_II_d2_neg (a c d : Int)
    (h_sum : 2 * d < a + c) (hc : 0 ≤ c)
    (h_bound : (a + 2 * c - d) * (a + 2 * c - d) < d * d + 4 * c * d) :
    d2Num a c d < 0 := by
  rw [d2Num_eq_factored]
  unfold d2Factored
  have hf1 : 0 < a + 2 * c - 2 * d := by omega
  have hf2 : (a + 2 * c - d) * (a + 2 * c - d) - d * d - 4 * c * d < 0 := by omega
  exact int_mul_neg_of_pos_of_neg hf1 hf2

/-- Analytic tail quadratic identity: `4*p^2 - 3*p*q >= 0` for all `p, q` with `q > 0` and `4*p >= 3*q`. -/
theorem analytic_tail_quadratic_nonneg (p q : Int) (hq : 0 < q) (hp : 3 * q ≤ 4 * p) :
    0 ≤ 4 * p * p - 3 * p * q := by
  have hp0 : 0 ≤ p := by omega
  have hdiff : 0 ≤ 4 * p - 3 * q := by omega
  have hmul := Int.mul_nonneg hp0 hdiff
  have heq : p * (4 * p - 3 * q) = 4 * p * p - 3 * p * q := by
    rw [Int.mul_sub]
    have h1 : p * (4 * p) = 4 * p * p := by ac_rfl
    have h2 : p * (3 * q) = 3 * p * q := by ac_rfl
    rw [h1, h2]
  rw [← heq]
  exact hmul

private theorem int_le_of_sq_le {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x * x ≤ y * y) :
    x ≤ y := by
  by_cases h : x ≤ y
  · exact h
  · have h1 : 0 < x - y := by omega
    have h2 : 0 < x + y := by omega
    have hprod := Int.mul_pos h1 h2
    have hid : (x - y) * (x + y) = x * x - y * y := by
      simp only [Int.sub_mul, Int.mul_add]
      have hc : y * x = x * y := by ac_rfl
      rw [hc]
      omega
    omega

/-- Analytic tail square-root elimination theorem for `c = p/q in [3/4, 1)`:
if `r = q*sqrt(1-c)` (`r^2 <= q*(q-p)`) and `s = q*sqrt(1+4c)` (`s^2 >= q*(q+4p)`),
then `2*(q - p) + 2*r <= q - 2*p + s`, i.e., `2(1-c) + 2*sqrt(1-c) <= 1 - 2c + sqrt(1+4c)`. -/
theorem analytic_tail_sqrt_ineq (p q r s : Int)
    (hq : 0 < q) (hp : 3 * q ≤ 4 * p) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr : r * r ≤ q * (q - p)) (hs : q * (q + 4 * p) ≤ s * s) :
    2 * (q - p) + 2 * r ≤ q - 2 * p + s := by
  have h_quad : 0 ≤ 4 * p * p - 3 * p * q := analytic_tail_quadratic_nonneg p q hq hp
  have h2pq : 0 ≤ 2 * p - q := by omega
  have h_r_sq_le : r * r ≤ (2 * p - q) * (2 * p - q) := by
    have hdiff : (2 * p - q) * (2 * p - q) - q * (q - p) = 4 * p * p - 3 * p * q := by
      simp only [Int.sub_mul, Int.mul_sub]
      have t1 : 2 * p * (2 * p) = 4 * p * p := by
        have : 2 * p * (2 * p) = (2 * 2) * (p * p) := by ac_rfl
        have : 4 * p * p = 4 * (p * p) := by ac_rfl
        omega
      have t2 : q * (2 * p) = 2 * (p * q) := by ac_rfl
      have t3 : 2 * p * q = 2 * (p * q) := by ac_rfl
      have t4 : q * p = p * q := by ac_rfl
      have t5 : 3 * p * q = 3 * (p * q) := by ac_rfl
      rw [t1, t2, t3, t4, t5]
      omega
    omega
  have h_r_le : r ≤ 2 * p - q := int_le_of_sq_le hr0 h2pq h_r_sq_le
  have h_sq_le : (q + 2 * r) * (q + 2 * r) ≤ s * s := by
    have h4r : 4 * (r * r) ≤ 4 * (q * (q - p)) :=
      Int.mul_le_mul_of_nonneg_left hr (by decide)
    have h4qr : 4 * q * r ≤ 4 * q * (2 * p - q) :=
      Int.mul_le_mul_of_nonneg_left h_r_le (by omega)
    have hexp : (q + 2 * r) * (q + 2 * r) = q * q + 4 * q * r + 4 * (r * r) := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : q * (2 * r) = 2 * (q * r) := by ac_rfl
      have t2 : 2 * r * q = 2 * (q * r) := by ac_rfl
      have t3 : 2 * r * (2 * r) = 4 * (r * r) := by
        have : 2 * r * (2 * r) = (2 * 2) * (r * r) := by ac_rfl
        omega
      have t4 : 4 * q * r = 4 * (q * r) := by ac_rfl
      rw [t1, t2, t3, t4]
      omega
    have hrhs : q * q + 4 * q * (2 * p - q) + 4 * (q * (q - p)) = q * (q + 4 * p) := by
      simp only [Int.mul_sub, Int.mul_add]
      have t1 : 4 * q * (2 * p) = 8 * (p * q) := by
        have : 4 * q * (2 * p) = (4 * 2) * (p * q) := by ac_rfl
        omega
      have t2 : 4 * q * q = 4 * (q * q) := by ac_rfl
      have t3 : 4 * (q * p) = 4 * (p * q) := by ac_rfl
      have t4 : q * (4 * p) = 4 * (p * q) := by ac_rfl
      rw [t1, t2, t3, t4]
      omega
    omega
  have h_q2r_le_s : q + 2 * r ≤ s := int_le_of_sq_le (by omega) hs0 h_sq_le
  omega

/-- Universal staircase monotonicity transfer for Regime II:
if `A` and `aII` are antitone, `A(c0) < a_k`, and `a_k <= aII(c1)`,
then `A(c) < aII(c)` for every `c` in `[c0, c1]`. -/
theorem staircase_regime_II_transfer {A aII : Int → Int} {c0 c1 ak c : Int}
    (hA_anti : ∀ x y, x ≤ y → A y ≤ A x)
    (haII_anti : ∀ x y, x ≤ y → aII y ≤ aII x)
    (hwit : A c0 < ak) (hstep : ak ≤ aII c1)
    (hc0 : c0 ≤ c) (hc1 : c ≤ c1) :
    A c < aII c := by
  have h1 : A c ≤ A c0 := hA_anti c0 c hc0
  have h2 : aII c1 ≤ aII c := haII_anti c c1 hc1
  omega

/-- Universal staircase dichotomy for Regime III boxes:
if `A` and `aII` are antitone, `A(c0) < a1`, and `a0 <= aII(c1)`,
then for every `c` in `[c0, c1]`, either `A(c) <= aII(c)` (Regime I/II)
or `a0 <= A(c) < a1` (Regime III box). -/
theorem staircase_regime_III_dichotomy {A aII : Int → Int} {c0 c1 a0 a1 c : Int}
    (hA_anti : ∀ x y, x ≤ y → A y ≤ A x)
    (haII_anti : ∀ x y, x ≤ y → aII y ≤ aII x)
    (hwit : A c0 < a1) (hlow : a0 ≤ aII c1)
    (hc0 : c0 ≤ c) (hc1 : c ≤ c1) :
    A c ≤ aII c ∨ (a0 ≤ A c ∧ A c < a1) := by
  match Int.decLe (A c) (aII c) with
  | isTrue h => exact Or.inl h
  | isFalse h =>
    have h1 : A c ≤ A c0 := hA_anti c0 c hc0
    have h2 : aII c1 ≤ aII c := haII_anti c c1 hc1
    exact Or.inr ⟨by omega, by omega⟩

/-- Universal convexity lower-bound lemma for the Unimodality Certification Criterion:
if `D1' < 0`, `t1 <= t <= t2`, and `D1 + (t2 - t1) * D1' > 0`,
then `D1 + (t - t1) * D1' > 0`. -/
theorem convexity_lower_bound (D1 D1p t1 t t2 : Int)
    (hDp : D1p < 0) (_ht1 : t1 ≤ t) (ht2 : t ≤ t2)
    (hcert : 0 < D1 + (t2 - t1) * D1p) :
    0 < D1 + (t - t1) * D1p := by
  have hdiff : 0 ≤ t2 - t := by omega
  have hneg : (t2 - t) * D1p ≤ 0 := int_mul_nonpos_of_nonneg_of_nonpos hdiff (by omega)
  have hid : (t2 - t1) * D1p = (t - t1) * D1p + (t2 - t) * D1p := by
    rw [← Int.add_mul]
    have ht : t - t1 + (t2 - t) = t2 - t1 := by omega
    rw [ht]
  omega

-- Exact cleared-denominator integer certificates for Regime II steps and Regime III lower edges:

/-- Regime II Step 1 (`c in [30/100, 36/100]`, `a_k = 184/100`). -/
theorem regime_II_step1_cert : (184 + 2 * 36 - 100 : Int) ^ 2 ≤ 100 * (100 + 4 * 36) := by decide

/-- Regime II Step 2 (`c in [36/100, 50/100]`, `a_k = 173/100`). -/
theorem regime_II_step2_cert : (173 + 2 * 50 - 100 : Int) ^ 2 ≤ 100 * (100 + 4 * 50) := by decide

/-- Regime II Step 3 (`c in [50/100, 75/100]`, `a_k = 150/100`). -/
theorem regime_II_step3_cert : (150 + 2 * 75 - 100 : Int) ^ 2 ≤ 100 * (100 + 4 * 75) := by decide

/-- Regime III Box 1 lower edge (`c1 = 12/100`, `a0 = 196/100`): `a0 <= a_II(c1)`. -/
theorem regime_III_box1_aII_cert : (196 + 2 * 12 - 100 : Int) ^ 2 ≤ 100 * (100 + 4 * 12) := by decide

/-- Regime III Box 2 lower edge (`c1 = 24/100`, `a0 = 191/100`): `a0 <= a_II(c1)`. -/
theorem regime_III_box2_aII_cert : (191 + 2 * 24 - 100 : Int) ^ 2 ≤ 100 * (100 + 4 * 24) := by decide

/-- Regime III Box 3 lower edge (`c1 = 30/100`, `a0 = 188/100`): `a0 <= a_II(c1)`. -/
theorem regime_III_box3_aII_cert : (188 + 2 * 30 - 100 : Int) ^ 2 ≤ 100 * (100 + 4 * 30) := by decide

end AlzerBerg
