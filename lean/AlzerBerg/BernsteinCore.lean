namespace AlzerBerg

/-- Degree-4 homogenized Bernstein basis function `B_i(p, D) = C(4, i) * p^i * (D - p)^(4 - i)`. -/
def bern4 (i : Nat) (p D : Int) : Int :=
  match i with
  | 0 => (D - p) * (D - p) * (D - p) * (D - p)
  | 1 => 4 * p * (D - p) * (D - p) * (D - p)
  | 2 => 6 * p * p * (D - p) * (D - p)
  | 3 => 4 * p * p * p * (D - p)
  | 4 => p * p * p * p
  | _ => 0

private theorem int_mul_nonneg3 {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c := Int.mul_nonneg (Int.mul_nonneg ha hb) hc

private theorem int_mul_nonneg4 {a b c d : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ a * b * c * d := Int.mul_nonneg (int_mul_nonneg3 ha hb hc) hd

/-- Nonnegativity of every degree-4 Bernstein weight for `0 <= p <= D`. -/
theorem bern4_nonneg (i : Nat) (p D : Int) (hp0 : 0 ≤ p) (hpD : p ≤ D) :
    0 ≤ bern4 i p D := by
  have hq : 0 ≤ D - p := by omega
  match i with
  | 0 => exact int_mul_nonneg4 hq hq hq hq
  | 1 =>
    show 0 ≤ 4 * p * (D - p) * (D - p) * (D - p)
    exact int_mul_nonneg4 (Int.mul_nonneg (by decide) hp0) hq hq hq
  | 2 =>
    show 0 ≤ 6 * p * p * (D - p) * (D - p)
    exact Int.mul_nonneg (int_mul_nonneg4 (by decide) hp0 hp0 hq) hq
  | 3 =>
    show 0 ≤ 4 * p * p * p * (D - p)
    exact Int.mul_nonneg (int_mul_nonneg4 (by decide) hp0 hp0 hp0) hq
  | 4 => exact int_mul_nonneg4 hp0 hp0 hp0 hp0
  | _ + 5 => exact Int.le_refl 0

private theorem binom_sq (q p : Int) :
    (q + p) * (q + p) = q * q + 2 * (q * p) + p * p := by
  simp only [Int.add_mul, Int.mul_add]
  have h : p * q = q * p := by ac_rfl
  rw [h]
  omega

private theorem binom_cube (q p : Int) :
    (q + p) * (q + p) * (q + p) =
      q * q * q + 3 * (q * q * p) + 3 * (q * p * p) + p * p * p := by
  rw [binom_sq]
  simp only [Int.add_mul, Int.mul_add]
  have h1 : 2 * (q * p) * q = 2 * (q * q * p) := by ac_rfl
  have h2 : p * p * q = q * p * p := by ac_rfl
  have h3 : 2 * (q * p) * p = 2 * (q * p * p) := by ac_rfl
  rw [h1, h2, h3]
  omega

/-- Exact binomial partition of unity: `sum_{i=0}^4 bern4 i p D = D^4`. -/
theorem bern4_partition_unity (p D : Int) :
    bern4 0 p D + bern4 1 p D + bern4 2 p D + bern4 3 p D + bern4 4 p D = D * D * D * D := by
  unfold bern4
  generalize hq : D - p = q
  have hDq : D = q + p := by omega
  rw [hDq, binom_cube]
  simp only [Int.add_mul, Int.mul_add]
  have t1 : 4 * p * q * q * q = 4 * (q * q * q * p) := by ac_rfl
  have t2 : 6 * p * p * q * q = 6 * (q * q * p * p) := by ac_rfl
  have t3 : 4 * p * p * p * q = 4 * (q * p * p * p) := by ac_rfl
  have r1 : 3 * (q * q * p) * q = 3 * (q * q * q * p) := by ac_rfl
  have r2 : 3 * (q * p * p) * q = 3 * (q * q * p * p) := by ac_rfl
  have r3 : p * p * p * q = q * p * p * p := by ac_rfl
  have r4 : 3 * (q * q * p) * p = 3 * (q * q * p * p) := by ac_rfl
  have r5 : 3 * (q * p * p) * p = 3 * (q * p * p * p) := by ac_rfl
  rw [t1, t2, t3, r1, r2, r3, r4, r5]
  omega

/-- Exact 1D Bernstein basis conversion for `4 * p * D^3`. -/
theorem bern4_monomial_1 (p D : Int) :
    bern4 1 p D + 2 * bern4 2 p D + 3 * bern4 3 p D + 4 * bern4 4 p D = 4 * p * D * D * D := by
  unfold bern4
  generalize hq : D - p = q
  have hDq : D = q + p := by omega
  rw [hDq]
  have hcube : 4 * p * (q + p) * (q + p) * (q + p) = 4 * p * ((q + p) * (q + p) * (q + p)) := by ac_rfl
  rw [hcube, binom_cube]
  simp only [Int.mul_add]
  have t1 : 4 * p * q * q * q = 4 * (p * q * q * q) := by ac_rfl
  have t2 : 2 * (6 * p * p * q * q) = 12 * (p * p * q * q) := by
    have : 2 * (6 * p * p * q * q) = (2 * 6) * (p * p * q * q) := by ac_rfl
    omega
  have t3 : 3 * (4 * p * p * p * q) = 12 * (p * p * p * q) := by
    have : 3 * (4 * p * p * p * q) = (3 * 4) * (p * p * p * q) := by ac_rfl
    omega
  have t4 : 4 * (p * p * p * p) = 4 * (p * p * p * p) := rfl
  have r1 : 4 * p * (q * q * q) = 4 * (p * q * q * q) := by ac_rfl
  have r2 : 4 * p * (3 * (q * q * p)) = 12 * (p * p * q * q) := by
    have : 4 * p * (3 * (q * q * p)) = (4 * 3) * (p * p * q * q) := by ac_rfl
    omega
  have r3 : 4 * p * (3 * (q * p * p)) = 12 * (p * p * p * q) := by
    have : 4 * p * (3 * (q * p * p)) = (4 * 3) * (p * p * p * q) := by ac_rfl
    omega
  have r4 : 4 * p * (p * p * p) = 4 * (p * p * p * p) := by ac_rfl
  rw [t1, t2, t3, t4, r1, r2, r3, r4]

/-- Exact 1D Bernstein basis conversion for `6 * p^2 * D^2`. -/
theorem bern4_monomial_2 (p D : Int) :
    bern4 2 p D + 3 * bern4 3 p D + 6 * bern4 4 p D = 6 * p * p * D * D := by
  unfold bern4
  generalize hq : D - p = q
  have hDq : D = q + p := by omega
  rw [hDq]
  have hsq : 6 * p * p * (q + p) * (q + p) = 6 * (p * p) * ((q + p) * (q + p)) := by ac_rfl
  rw [hsq, binom_sq]
  simp only [Int.mul_add]
  have t1 : 6 * p * p * q * q = 6 * (p * p * q * q) := by ac_rfl
  have t2 : 3 * (4 * p * p * p * q) = 12 * (p * p * p * q) := by
    have : 3 * (4 * p * p * p * q) = (3 * 4) * (p * p * p * q) := by ac_rfl
    omega
  have r1 : 6 * (p * p) * (q * q) = 6 * (p * p * q * q) := by ac_rfl
  have r2 : 6 * (p * p) * (2 * (q * p)) = 12 * (p * p * p * q) := by
    have : 6 * (p * p) * (2 * (q * p)) = (6 * 2) * (p * p * p * q) := by ac_rfl
    omega
  have r3 : 6 * (p * p) * (p * p) = 6 * (p * p * p * p) := by ac_rfl
  rw [t1, t2, r1, r2, r3]

/-- Exact 1D Bernstein basis conversion for `4 * p^3 * D`. -/
theorem bern4_monomial_3 (p D : Int) :
    bern4 3 p D + 4 * bern4 4 p D = 4 * p * p * p * D := by
  show 4 * p * p * p * (D - p) + 4 * (p * p * p * p) = 4 * p * p * p * D
  generalize hq : D - p = q
  have hDq : D = q + p := by omega
  rw [hDq, Int.mul_add]
  have r1 : 4 * p * p * p * p = 4 * (p * p * p * p) := by ac_rfl
  rw [r1]

/-- Exact 1D Bernstein basis conversion for `p^4`. -/
theorem bern4_monomial_4 (p D : Int) : bern4 4 p D = p * p * p * p := rfl

/-- Universal 1D Bernstein convex-combination lower bound: if `B i >= M` for `i = 0..4`
and `0 <= p <= D`, then `sum_{i=0}^4 B i * bern4 i p D >= M * D^4`. -/
theorem bern4_1d_lower_bound (B : Nat → Int) (M p D : Int)
    (hp0 : 0 ≤ p) (hpD : p ≤ D)
    (h0 : M ≤ B 0) (h1 : M ≤ B 1) (h2 : M ≤ B 2) (h3 : M ≤ B 3) (h4 : M ≤ B 4) :
    M * (D * D * D * D) ≤
      B 0 * bern4 0 p D + B 1 * bern4 1 p D + B 2 * bern4 2 p D + B 3 * bern4 3 p D + B 4 * bern4 4 p D := by
  have w0 := bern4_nonneg 0 p D hp0 hpD
  have w1 := bern4_nonneg 1 p D hp0 hpD
  have w2 := bern4_nonneg 2 p D hp0 hpD
  have w3 := bern4_nonneg 3 p D hp0 hpD
  have w4 := bern4_nonneg 4 p D hp0 hpD
  have m0 := Int.mul_le_mul_of_nonneg_right h0 w0
  have m1 := Int.mul_le_mul_of_nonneg_right h1 w1
  have m2 := Int.mul_le_mul_of_nonneg_right h2 w2
  have m3 := Int.mul_le_mul_of_nonneg_right h3 w3
  have m4 := Int.mul_le_mul_of_nonneg_right h4 w4
  have hsum := bern4_partition_unity p D
  rw [← hsum]
  simp only [Int.mul_add]
  omega

/-- 2D degree-(4,4) Bernstein evaluation of a 5x5 coefficient function `B i j`. -/
def bern4_2d_eval (B : Nat → Nat → Int) (p q D : Int) : Int :=
  (B 0 0 * bern4 0 q D + B 0 1 * bern4 1 q D + B 0 2 * bern4 2 q D + B 0 3 * bern4 3 q D + B 0 4 * bern4 4 q D) * bern4 0 p D +
  (B 1 0 * bern4 0 q D + B 1 1 * bern4 1 q D + B 1 2 * bern4 2 q D + B 1 3 * bern4 3 q D + B 1 4 * bern4 4 q D) * bern4 1 p D +
  (B 2 0 * bern4 0 q D + B 2 1 * bern4 1 q D + B 2 2 * bern4 2 q D + B 2 3 * bern4 3 q D + B 2 4 * bern4 4 q D) * bern4 2 p D +
  (B 3 0 * bern4 0 q D + B 3 1 * bern4 1 q D + B 3 2 * bern4 2 q D + B 3 3 * bern4 3 q D + B 3 4 * bern4 4 q D) * bern4 3 p D +
  (B 4 0 * bern4 0 q D + B 4 1 * bern4 1 q D + B 4 2 * bern4 2 q D + B 4 3 * bern4 3 q D + B 4 4 * bern4 4 q D) * bern4 4 p D

/-- Universal 2D degree-(4,4) Bernstein convex-combination lower bound theorem:
if `B i j >= M` for all `0 <= i, j <= 4` and `0 <= p <= D`, `0 <= q <= D`,
then `bern4_2d_eval B p q D >= M * D^8`. -/
theorem bern4_2d_lower_bound (B : Nat → Nat → Int) (M p q D : Int)
    (hp0 : 0 ≤ p) (hpD : p ≤ D) (hq0 : 0 ≤ q) (hqD : q ≤ D)
    (hB : ∀ i j, i ≤ 4 → j ≤ 4 → M ≤ B i j) :
    M * (D * D * D * D) * (D * D * D * D) ≤ bern4_2d_eval B p q D := by
  unfold bern4_2d_eval
  have hr0 := bern4_1d_lower_bound (B 0) M q D hq0 hqD
    (hB 0 0 (by decide) (by decide)) (hB 0 1 (by decide) (by decide))
    (hB 0 2 (by decide) (by decide)) (hB 0 3 (by decide) (by decide)) (hB 0 4 (by decide) (by decide))
  have hr1 := bern4_1d_lower_bound (B 1) M q D hq0 hqD
    (hB 1 0 (by decide) (by decide)) (hB 1 1 (by decide) (by decide))
    (hB 1 2 (by decide) (by decide)) (hB 1 3 (by decide) (by decide)) (hB 1 4 (by decide) (by decide))
  have hr2 := bern4_1d_lower_bound (B 2) M q D hq0 hqD
    (hB 2 0 (by decide) (by decide)) (hB 2 1 (by decide) (by decide))
    (hB 2 2 (by decide) (by decide)) (hB 2 3 (by decide) (by decide)) (hB 2 4 (by decide) (by decide))
  have hr3 := bern4_1d_lower_bound (B 3) M q D hq0 hqD
    (hB 3 0 (by decide) (by decide)) (hB 3 1 (by decide) (by decide))
    (hB 3 2 (by decide) (by decide)) (hB 3 3 (by decide) (by decide)) (hB 3 4 (by decide) (by decide))
  have hr4 := bern4_1d_lower_bound (B 4) M q D hq0 hqD
    (hB 4 0 (by decide) (by decide)) (hB 4 1 (by decide) (by decide))
    (hB 4 2 (by decide) (by decide)) (hB 4 3 (by decide) (by decide)) (hB 4 4 (by decide) (by decide))
  exact bern4_1d_lower_bound
    (fun i => B i 0 * bern4 0 q D + B i 1 * bern4 1 q D + B i 2 * bern4 2 q D + B i 3 * bern4 3 q D + B i 4 * bern4 4 q D)
    (M * (D * D * D * D)) p D hp0 hpD hr0 hr1 hr2 hr3 hr4

-- Exact integer 5x5 Bernstein matrices for D'''(0) on the three Regime III boxes:

/-- Box 1 (`c in [0, 3/25]`, `a in [49/25, 23/10]`): `21600000000 * B_{i,j}`. -/
def box1B (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 65039856 | 0, 1 => 65062320 | 0, 2 => 62746800 | 0, 3 => 58902000 | 0, 4 => 54150000
  | 1, 0 => 53821080 | 1, 1 => 53746236 | 1, 2 => 51722640 | 1, 3 => 48492900 | 1, 4 => 44613000
  | 2, 0 => 45481900 | 2, 1 => 45601060 | 2, 2 => 44098276 | 2, 3 => 41650060 | 2, 4 => 38746300
  | 3, 0 => 40110750 | 3, 1 => 40582575 | 3, 2 => 39696840 | 3, 3 => 38063961 | 3, 4 => 36107730
  | 4, 0 => 37044375 | 4, 1 => 37894875 | 4, 2 => 37589775 | 4, 3 => 36673395 | 4, 4 => 35503431
  | _, _ => 0

/-- Box 2 (`c in [3/25, 6/25]`, `a in [191/100, 43/20]`): `115200000000 * B_{i,j}`. -/
def box2B (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 321288125 | 0, 1 => 293289125 | 0, 2 => 259602125 | 0, 3 => 223752245 | 0, 4 => 188269277
  | 1, 0 => 279189125 | 1, 1 => 254268125 | 1, 2 => 224730485 | 1, 3 => 193852493 | 1, 4 => 163915109
  | 2, 0 => 247146125 | 2, 1 => 225683285 | 2, 2 => 200509277 | 2, 3 => 174651557 | 2, 4 => 150142253
  | 3, 0 => 224537045 | 3, 1 => 206663693 | 3, 2 => 185818757 | 3, 3 => 164780861 | 3, 4 => 145333301
  | 4, 0 => 209744477 | 4, 1 => 195343109 | 4, 2 => 178543853 | 4, 3 => 161876501 | 4, 4 => 146875517
  | _, _ => 0

/-- Box 3 (`c in [6/25, 3/10]`, `a in [47/25, 49/25]`): `2700000000 * B_{i,j}`. -/
def box3B (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 4721502 | 0, 1 => 4273086 | 0, 2 => 3825048 | 0, 3 => 3385164 | 0, 4 => 2959752
  | 1, 0 => 4499658 | 1, 1 => 4073031 | 1, 2 => 3648024 | 1, 3 => 3232170 | 1, 4 => 2831544
  | 2, 0 => 4306382 | 2, 1 => 3901472 | 2, 2 => 3499316 | 2, 3 => 3107204 | 2, 4 => 2730968
  | 3, 0 => 4140378 | 3, 1 => 3757005 | 3, 2 => 3377412 | 3, 3 => 3008646 | 3, 4 => 2656296
  | 4, 0 => 4000062 | 4, 1 => 3637938 | 4, 2 => 3280512 | 4, 3 => 2934588 | 4, 4 => 2605512
  | _, _ => 0

/-- All 25 Bernstein coefficients of Box 1 are `>= 35488800` (`= 1643/1000000 * 21600000000`). -/
theorem box1B_all_ge : ∀ i j, i ≤ 4 → j ≤ 4 → (35488800 : Int) ≤ box1B i j := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide
  | i + 5, _ => omega
  | _, j + 5 => omega

/-- All 25 Bernstein coefficients of Box 2 are `>= 145267200` (`= 1261/1000000 * 115200000000`). -/
theorem box2B_all_ge : ∀ i j, i ≤ 4 → j ≤ 4 → (145267200 : Int) ≤ box2B i j := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide
  | i + 5, _ => omega
  | _, j + 5 => omega

/-- All 25 Bernstein coefficients of Box 3 are `>= 2605500` (`= 193/200000 * 2700000000`). -/
theorem box3B_all_ge : ∀ i j, i ≤ 4 → j ≤ 4 → (2605500 : Int) ≤ box3B i j := by
  intro i j hi hj
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => decide
  | i + 5, _ => omega
  | _, j + 5 => omega

/-- Universal Box 1 lower bound for all `0 <= p <= D`, `0 <= q <= D`. -/
theorem box1_bernstein_lower (p q D : Int) (hp0 : 0 ≤ p) (hpD : p ≤ D) (hq0 : 0 ≤ q) (hqD : q ≤ D) :
    35488800 * (D * D * D * D) * (D * D * D * D) ≤ bern4_2d_eval box1B p q D :=
  bern4_2d_lower_bound box1B 35488800 p q D hp0 hpD hq0 hqD box1B_all_ge

/-- Universal Box 2 lower bound for all `0 <= p <= D`, `0 <= q <= D`. -/
theorem box2_bernstein_lower (p q D : Int) (hp0 : 0 ≤ p) (hpD : p ≤ D) (hq0 : 0 ≤ q) (hqD : q ≤ D) :
    145267200 * (D * D * D * D) * (D * D * D * D) ≤ bern4_2d_eval box2B p q D :=
  bern4_2d_lower_bound box2B 145267200 p q D hp0 hpD hq0 hqD box2B_all_ge

/-- Universal Box 3 lower bound for all `0 <= p <= D`, `0 <= q <= D`. -/
theorem box3_bernstein_lower (p q D : Int) (hp0 : 0 ≤ p) (hpD : p ≤ D) (hq0 : 0 ≤ q) (hqD : q ≤ D) :
    2605500 * (D * D * D * D) * (D * D * D * D) ≤ bern4_2d_eval box3B p q D :=
  bern4_2d_lower_bound box3B 2605500 p q D hp0 hpD hq0 hqD box3B_all_ge

/-- Box 1 rational upper bound `r_up = 145/10000` satisfies `r_up^2 >= u2^5 = (21/115)^5`. -/
theorem box1_rup_sq_ge_u2_pow5 :
    (21 : Int) ^ 5 * (10000 : Int) ^ 2 ≤ (145 : Int) ^ 2 * (115 : Int) ^ 5 := by decide

/-- Box 2 rational upper bound `r_up = 141/10000` satisfies `r_up^2 >= u2^5 = (39/215)^5`. -/
theorem box2_rup_sq_ge_u2_pow5 :
    (39 : Int) ^ 5 * (10000 : Int) ^ 2 ≤ (141 : Int) ^ 2 * (215 : Int) ^ 5 := by decide

/-- Box 3 rational upper bound `r_up = 65/10000` satisfies `r_up^2 >= u2^5 = (13/98)^5`. -/
theorem box3_rup_sq_ge_u2_pow5 :
    (13 : Int) ^ 5 * (10000 : Int) ^ 2 ≤ (65 : Int) ^ 2 * (98 : Int) ^ 5 := by decide

/-- Box 1 strict margin: `l3_rat < 1643/1000000`. -/
theorem box1_l3_lt_M1 :
    (1569694805145263671875000000000 : Int) * 1000000 <
      1643 * 1598398721696509285121606289387353 := by decide

/-- Box 2 strict margin: `l3_rat < 1261/1000000`. -/
theorem box2_l3_lt_M2 :
    (3726664381440000000000000000000000000000 : Int) * 1000000 <
      1261 * 3926780679373113488812304803362897516298387 := by decide

/-- Box 3 strict margin: `l3_rat < 193/200000`. -/
theorem box3_l3_lt_M3 :
    (33071845722198486328125000000000 : Int) * 200000 <
      193 * 84559160715016405979638410295086637 := by decide

end AlzerBerg
