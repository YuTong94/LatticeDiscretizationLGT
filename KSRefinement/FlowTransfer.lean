import KSRefinement.Block
import KSRefinement.Observe

/-!
# From link errors at positive time to the Wilson observables in (H2)

Use unit quaternions with chordal distance. Side transports on a common
reference connection are independent of the subdivision. The input below
is equality of the four exact side transports between meshes, not a bound
on the Wilson observables. Telescoping cancels the number of links against
the physical mesh, even for a list with overlapping or repeated rectangles.
-/

noncomputable section
namespace KS.FlowTransfer
open Wilson Real

/-- The unit-quaternion chordal distance. -/
def chord (p q : SU2) := ‖(p : Quaternion ℝ) - (q : Quaternion ℝ)‖

theorem chord_triangle (p q r : SU2) : chord p r ≤ chord p q + chord q r :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem chord_mul (p q r s : SU2) : chord (p*q) (r*s) ≤ chord p r + chord q s := by
  refine (chord_triangle _ (r*q) _).trans ?_
  change ‖(p : Quaternion ℝ) * q - (r : Quaternion ℝ) * q‖ +
    ‖(r : Quaternion ℝ) * q - (r : Quaternion ℝ) * s‖ ≤ _
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Block.norm_unit, Block.norm_unit, one_mul, mul_one]
  exact le_rfl

theorem chord_inv (p q : SU2) : chord p⁻¹ q⁻¹ = chord p q := by
  change ‖star (p : Quaternion ℝ) - star (q : Quaternion ℝ)‖ = _
  rw [← star_sub, norm_star]
  rfl

theorem trace_chord (p q : SU2) : |normalizedTrace p - normalizedTrace q| ≤ chord p q := by
  simpa only [Quaternion.inner_def, star_one, mul_one, norm_one, normalizedTrace, chord,
    Quaternion.re_sub] using
    abs_real_inner_le_norm ((p : Quaternion ℝ) - (q : Quaternion ℝ)) (1 : Quaternion ℝ)

variable {n : ℕ}

private theorem holonomy_mpr (U : Config n) {x y z : Vertex n}
    (h : Wilson.Path x y = Wilson.Path x z) (p : Wilson.Path x z) (e : y = z) :
    holonomy U (h.mpr p) = holonomy U p := by
  subst z
  rfl

private theorem holonomy_mp (U : Config n) {x y z : Vertex n}
    (h : Wilson.Path x y = Wilson.Path x z) (p : Wilson.Path x y) (e : y = z) :
    holonomy U (h.mp p) = holonomy U p := by
  subst z
  rfl

def side (U : Config n) (x : Vertex n) (i : Fin 2) (k : ℕ) :=
  holonomy U (straight x i k)

theorem side_zero (U : Config n) (x : Vertex n) (i : Fin 2) : side U x i 0 = 1 := by
  unfold side
  rw [straight, holonomy_mpr _ _ _ (by simp)]
  rfl

theorem side_succ (U : Config n) (x : Vertex n) (i : Fin 2) (k : ℕ) :
    side U x i (k+1) = side U x i k * U (x + k • axis i) i := by
  unfold side
  rw [straight, holonomy_mpr _ _ _ (by rw [succ_nsmul]),
    holonomy_mp _ _ _ (by simp [add_assoc])]
  rfl

theorem side_error {U V : Config n} {ε : ℝ}
    (he : ∀ x i, chord (U x i) (V x i) ≤ ε) (x : Vertex n) (i : Fin 2) (k : ℕ) :
    chord (side U x i k) (side V x i k) ≤ k * ε := by
  induction k with
  | zero => simp [side_zero, chord]
  | succ k ih =>
    rw [side_succ, side_succ, Nat.cast_succ, add_mul, one_mul]
    exact (chord_mul _ _ _ _).trans (add_le_add ih (he _ _))

/-- The four positively oriented side transports, including the top and
left sides before reversal. -/
def sides (U : Config n) (x : Vertex n) (w h : ℕ) : SU2 × SU2 × SU2 × SU2 :=
  (side U x 0 w, side U (x + w • axis 0) 1 h,
    side U x 1 h, side U (x + h • axis 1) 0 w)

def closeSides (d : SU2 × SU2 × SU2 × SU2) :=
  d.1 * d.2.1 * (d.2.2.1 * d.2.2.2)⁻¹

theorem rectangle_sides (U : Config n) (x : Vertex n) (w h : ℕ) :
    holonomy U (rectangle x w h) = closeSides (sides U x w h) := by
  unfold rectangle
  dsimp only
  rw [holonomy, holonomy, holonomy, holonomy_mpr _ _ _ (by rw [add_right_comm])]
  rfl

theorem rectangle_error {U V : Config n} {ε : ℝ}
    (he : ∀ x i, chord (U x i) (V x i) ≤ ε) (x : Vertex n) (w h : ℕ) :
    |normalizedTrace (holonomy U (rectangle x w h)) -
      normalizedTrace (holonomy V (rectangle x w h))| ≤ 2*(w + (h:ℝ))*ε := by
  rw [rectangle_sides, rectangle_sides]
  unfold closeSides sides
  refine (trace_chord _ _).trans ((chord_mul _ _ _ _).trans ?_)
  rw [chord_inv]
  exact (add_le_add
    ((chord_mul _ _ _ _).trans (add_le_add (side_error he _ _ _) (side_error he _ _ _)))
    ((chord_mul _ _ _ _).trans (add_le_add (side_error he _ _ _) (side_error he _ _ _)))).trans_eq
    (by ring)


/-- Initial-grid perimeter measured in links. -/
def perimeter (r : Rectangle) : ℝ := 2 * ((r.width:ℝ) + r.height)

def total (γ : List Rectangle) := (γ.map perimeter).sum

theorem total_nonneg (γ : List Rectangle) : 0 ≤ total γ := by
  induction γ with
  | nil => exact le_rfl
  | cons r γ ih =>
    change 0 ≤ perimeter r + total γ
    exact add_nonneg (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ih

def base (N j : ℕ) (r : Rectangle) : Vertex (N * 2^j) :=
  (↑(r.x * 2^j), ↑(r.y * 2^j))

def exactSides (N j : ℕ) (r : Rectangle) (U : Config (N * 2^j)) :=
  sides U (base N j r) (r.width * 2^j) (r.height * 2^j)

variable {N m j : ℕ}

/-- Physical field error E costs (a/2^j)*E on a single link. The factor
2^j in the lattice perimeter cancels with this spacing. A gauge change is
allowed independently for each loop time. -/
theorem loop_error {Φ : Flow (N * 2^j)} {U V : Config (N * 2^j)}
    {a E : ℝ} (r : Rectangle) (g : Gauge (N * 2^j))
    (he : ∀ x i, chord (gauge g (Φ r.time U) x i) (V x i) ≤ a / 2^j * E) :
    |loopValue Φ (r.onMesh N j) U - normalizedTrace (closeSides (exactSides N j r V))| ≤
      perimeter r * a * E := by
  have h := rectangle_error he (base N j r) (r.width * 2^j) (r.height * 2^j)
  rw [holonomy_gauge, normalizedTrace_conj, rectangle_sides V] at h
  refine h.trans_eq ?_
  push_cast
  unfold perimeter
  field_simp

/-- Each grid has its own terminal gauge and exact reference links. Their
four side products must coincide for the same physical rectangle. -/
structure Aligned (Φ : Flow (N * 2^m)) (Ψ : Flow (N * 2^j))
    (U : Config (N * 2^m)) (V : Config (N * 2^j)) (r : Rectangle) (a E : ℝ) where
  fine : Config (N * 2^m)
  coarse : Config (N * 2^j)
  gf : Gauge (N * 2^m)
  gc : Gauge (N * 2^j)
  matchSides : exactSides N m r fine = exactSides N j r coarse
  left : ∀ x i, chord (gauge gf (Φ r.time U) x i) (fine x i) ≤ a / 2^m * E
  right : ∀ x i, chord (gauge gc (Ψ r.time V) x i) (coarse x i) ≤ a / 2^j * E

variable {Φ : Flow (N * 2^m)} {Ψ : Flow (N * 2^j)}
    {U : Config (N * 2^m)} {V : Config (N * 2^j)} {a E : ℝ}

theorem Aligned.pair {r : Rectangle} (h : Aligned Φ Ψ U V r a E) :
    |loopValue Φ (r.onMesh N m) U - loopValue Ψ (r.onMesh N j) V| ≤
      2 * perimeter r * a * E := by
  have hl := loop_error (N := N) (j := m) (Φ := Φ) (U := U) r h.gf h.left
  have hr := loop_error (N := N) (j := j) (Φ := Ψ) (U := V) r h.gc h.right
  rw [h.matchSides] at hl
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hr).trans_eq (by ring))

private theorem product_error {x y u v : ℝ} (hy : |y| ≤ 1) (hu : |u| ≤ 1) :
    |x*u-y*v| ≤ |x-y| + |u-v| := by
  rw [show x*u-y*v = (x-y)*u + y*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu)
    (mul_le_of_le_one_left (abs_nonneg _) hy)

/-- Telescoping the products preserves the sum of the individual errors. -/
theorem observable_error (γ : List Rectangle)
    (h : ∀ r ∈ γ, Nonempty (Aligned Φ Ψ U V r a E)) :
    |observable Φ (γ.map (Rectangle.onMesh N m)) U -
      observable Ψ (γ.map (Rectangle.onMesh N j)) V| ≤ 2 * total γ * a * E := by
  induction γ with
  | nil => simp [observable, total]
  | cons r γ ih =>
    obtain ⟨hr⟩ := h r List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem r hq))
    change |loopValue Φ (r.onMesh N m) U * observable Φ (γ.map (Rectangle.onMesh N m)) U -
      loopValue Ψ (r.onMesh N j) V * observable Ψ (γ.map (Rectangle.onMesh N j)) V| ≤
      2 * (perimeter r + total γ) * a * E
    exact (product_error (abs_loopValue_le_one _ _ _) (abs_observable_le_one _ _ _)).trans
      ((add_le_add hr.pair ht).trans_eq (by ring))


/-- Separate the error in the physical link field from the link quadrature
error. The latter is quadratic in the spacing. -/
structure Sampled (P : Flow n) (Y : Config n) (r : Rectangle) (mesh Z W : ℝ) where
  g : Gauge n
  sample : Config n
  reference : Config n
  field : ∀ x i, chord (gauge g (P r.time Y) x i) (sample x i) ≤ mesh * Z
  quadrature : ∀ x i, chord (sample x i) (reference x i) ≤ mesh^2 * W

variable {b δ Z W : ℝ}

theorem Sampled.error {P : Flow n} {Y : Config n} {r : Rectangle} {mesh : ℝ}
    (d : Sampled P Y r mesh Z W) (hr : 0 ≤ mesh) (hb : mesh ≤ b) (hW : 0 ≤ W) (x i) :
    chord (gauge d.g (P r.time Y) x i) (d.reference x i) ≤ mesh * (Z + b * W) := by
  refine (chord_triangle _ (d.sample x i) _).trans ((add_le_add
    (d.field x i) (d.quadrature x i)).trans ?_)
  rw [mul_add, sq, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hr) hW)

/-- The two grids need the same reference only at the level of side
transports. They need not have the same mesh or terminal gauge. -/
structure Reference (Φ : Flow (N * 2^m)) (Ψ : Flow (N * 2^j))
    (U : Config (N * 2^m)) (V : Config (N * 2^j)) (r : Rectangle) (a Z W : ℝ) where
  left : Sampled Φ U r (a / 2^m) Z W
  right : Sampled Ψ V r (a / 2^j) Z W
  sides_eq : exactSides N m r left.reference = exactSides N j r right.reference

def Reference.align {r : Rectangle} (d : Reference Φ Ψ U V r a Z W)
    (ha : 0 ≤ a) (hm : j ≤ m) (hb : a / 2^j = b) (hW : 0 ≤ W) :
    Aligned Φ Ψ U V r a (Z+b*W) where
  fine := d.left.reference
  coarse := d.right.reference
  gf := d.left.g
  gc := d.right.g
  matchSides := d.sides_eq
  left := d.left.error (by positivity) ((div_le_div_of_nonneg_left ha (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)).trans_eq hb) hW
  right := d.right.error (by positivity) hb.le hW

/-- Sum of the four terms in the deterministic comparison (H2). -/
def budget (b δ mismatch : ℝ) := mismatch + δ ^ (17/100:ℝ) +
  b * δ ^ (-53/100:ℝ) + b^2 * δ ^ (-1265/1000:ℝ)

theorem budget_ge {mismatch : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : 0 ≤ mismatch) : b ≤ budget b δ mismatch := by
  have h := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ' (by norm_num : (-53/100:ℝ) ≤ 0)) hb
  rw [mul_one] at h
  unfold budget
  exact h.trans ((le_add_of_nonneg_left (add_nonneg he (rpow_nonneg hδ.le _))).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (rpow_nonneg hδ.le _))))

/-- The bootstrap is only required when its proposed bound is at most one.
The complementary case follows from the trace bounds. -/
def Bootstrap (Φ : Flow (N * 2^m)) (Ψ : Flow (N * 2^j))
    (U : Config (N * 2^m)) (V : Config (N * 2^j))
    (γ : List Rectangle) (a b ε W : ℝ) : Prop :=
  W * (ε + b) ≤ 1 →
    ∀ r ∈ γ, Nonempty (Reference Φ Ψ U V r a (W*(ε+b)) W)

/-- The deterministic final transfer with a free amplification factor.
It suffices to bound W, the common stability and quadrature constant. -/
theorem H2 {γ : List Rectangle} {mismatch K : ℝ}
    (ha : 0 ≤ a) (hm : j ≤ m) (hb : a/2^j = b)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ mismatch) (hW : 0 ≤ W)
    (hK : (4 + 6*total γ*a)*W ≤ K)
    (h : Bootstrap Φ Ψ U V γ a b (budget b δ mismatch) W) :
    |observable Φ (γ.map (Rectangle.onMesh N m)) U -
      observable Ψ (γ.map (Rectangle.onMesh N j)) V| ≤
      min 2 (K * budget b δ mismatch) := by
  have htwo : |observable Φ (γ.map (Rectangle.onMesh N m)) U -
      observable Ψ (γ.map (Rectangle.onMesh N j)) V| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_observable_le_one _ _ _)
      (abs_observable_le_one _ _ _)).trans_eq (by norm_num))
  refine le_min htwo ?_
  let ε := budget b δ mismatch
  have hb₀ : 0 ≤ b := hb ▸ div_nonneg ha (by positivity)
  have hε : b ≤ ε := budget_ge hb₀ hδ hδ' he
  have hε₀ := hb₀.trans hε
  have ht := total_nonneg γ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hε₀)
  by_cases hsmall : W*(ε+b) ≤ 1
  · have hd (r : Rectangle) (hr : r ∈ γ) : Nonempty (Aligned Φ Ψ U V r a (W*(ε+b)+b*W)) := by
      obtain ⟨d⟩ := h hsmall r hr
      exact ⟨d.align ha hm hb hW⟩
    refine (observable_error γ hd).trans ?_
    have bound : W*(ε+b)+b*W ≤ 3 * W * ε := by
      linarith [mul_le_mul_of_nonneg_left hε hW]
    refine le_trans (mul_le_mul_of_nonneg_left bound (by positivity)) ?_
    linarith only [mul_nonneg hW hε₀]
  · refine htwo.trans ?_
    have hbig : 1 < W*(ε+b) := lt_of_not_ge hsmall
    linarith only [hbig, mul_le_mul_of_nonneg_left hε hW,
      mul_nonneg (mul_nonneg ht ha) (mul_nonneg hW hε₀)]

/-- Propagate the scalar stability estimate through any finite list of time
intervals. A local step estimate is needed only while the error is at most one.
The term b is retained as an inhomogeneous consistency cost at each step. -/
theorem propagate {P Q ε : ℝ} {J : ℕ} (z : ℕ → ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h0 : z 0 ≤ Q*(ε+b))
    (hs : ∀ l < J, z l ≤ 1 → z (l+1) ≤ P*(z l + b))
    (hW : (P+1)^J * (Q+1) ≤ W) (hsmall : W*(ε+b) ≤ 1) :
    z J ≤ W*(ε+b) := by
  let w := fun l : ℕ => (P+1)^l * (Q+1) * (ε+b)
  have hpow : 1 ≤ P+1 := le_add_of_nonneg_left hP
  have htop (l : ℕ) (hl : l ≤ J) : w l ≤ W*(ε+b) := by
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hpow hl)
        (by linarith : 0 ≤ Q+1)).trans hW) (add_nonneg hε hb)
  have low (l : ℕ) : b ≤ w l :=
    (le_add_of_nonneg_left hε).trans (le_mul_of_one_le_left (add_nonneg hε hb)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hpow) (le_add_of_nonneg_left hQ)))
  have h (l : ℕ) (hl : l ≤ J) : z l + b ≤ w l := by
    induction l with
    | zero =>
      simp only [w, pow_zero, one_mul]
      linarith
    | succ l ih =>
      have hj := Nat.le_of_succ_le hl
      have hi := ih hj
      have hh := hs l hl ((le_add_of_nonneg_right hb).trans
        (hi.trans ((htop l hj).trans hsmall)))
      have hw : w (l+1) = P * w l + w l := by unfold w; rw [pow_succ]; ring
      rw [hw]
      exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left hi hP)) (low l)
  exact (le_add_of_nonneg_right hb).trans ((h J le_rfl).trans (htop J le_rfl))

/-- The original link error can be increased to a common terminal bound. -/
def Sampled.enlarge {P : Flow n} {Y : Config n} {r : Rectangle} {mesh Z' : ℝ}
    (s : Sampled P Y r mesh Z W) (hm : 0 ≤ mesh) (hZ : Z ≤ Z') :
    Sampled P Y r mesh Z' W :=
  { s with field := fun x i => (s.field x i).trans (mul_le_mul_of_nonneg_left hZ hm) }

/-- A finite stability calculation for each insertion time. The input
short-time estimate and per-interval recurrence involve physical field
errors, not errors of the Wilson observables. -/
structure Intervals (Φ : Flow (N * 2^m)) (Ψ : Flow (N * 2^j))
    (U : Config (N * 2^m)) (V : Config (N * 2^j))
    (r : Rectangle) (a b ε W : ℝ) where
  count : ℕ
  z : ℕ → ℝ
  P : ℝ
  Q : ℝ
  hP : 0 ≤ P
  hQ : 0 ≤ Q
  initial : z 0 ≤ Q*(ε+b)
  step : ∀ l < count, z l ≤ 1 → z (l+1) ≤ P*(z l + b)
  size : (P+1)^count * (Q+1) ≤ W
  final : z count ≤ 1 → Reference Φ Ψ U V r a (z count) W

/-- A bounded one-step loss P, at most L z^k intervals and any fixed
polynomial initial loss R z^d suffice for the exponential size estimate
in Intervals. In §9 one takes z = 1 + M and k = 240000. -/
theorem polynomial_amplification {P Q z L R B : ℝ} {J k d : ℕ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hz : 1 ≤ z) (hk : 1 ≤ k)
    (hJ : (J:ℝ) ≤ L*z^k) (hpref : Q ≤ R*z^d)
    (hB : L*P + R + d ≤ B) :
    (P+1)^J * (Q+1) ≤ exp (B*z^k) := by
  have hz₀ := zero_le_one.trans hz
  have hz' : z ≤ z^k := by simpa using pow_le_pow_right₀ hz hk
  have hstep : (P+1)^J ≤ exp ((J:ℝ)*P) := by
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp P) J
  have hinit : Q+1 ≤ exp (R+(d:ℝ)*z) := by
    rw [exp_add, exp_natCast_mul]
    have he : z ≤ exp z := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp z)
    refine (add_le_add hpref (one_le_pow₀ hz (n := d))).trans ?_
    rw [← one_mul (z^d), ← mul_assoc, mul_one, ← add_mul]
    exact mul_le_mul (add_one_le_exp R) (pow_le_pow_left₀ hz₀ he d)
      (pow_nonneg hz₀ _) (exp_pos _).le
  refine (mul_le_mul hstep hinit (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (pow_nonneg hz₀ _))
  linarith only [mul_le_mul_of_nonneg_right hJ hP,
    le_mul_of_one_le_right hR (one_le_pow₀ hz (n := k)),
    mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ) d)]

theorem bootstrap_of_intervals {γ : List Rectangle} {ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (h : ∀ r ∈ γ, Nonempty (Intervals Φ Ψ U V r a b ε W)) :
    Bootstrap Φ Ψ U V γ a b ε W := by
  intro hsmall r hr
  obtain ⟨d⟩ := h r hr
  have htop := propagate d.z hb hε d.hP d.hQ d.initial d.step d.size hsmall
  let q := d.final (htop.trans hsmall)
  exact ⟨q.left.enlarge (by positivity) htop, q.right.enlarge (by positivity) htop, q.sides_eq⟩

/-- Absorb the total physical length and the constant for the complementary
bootstrap case into the exponential in (H2). -/
theorem absorb_length {A B M : ℝ} {γ : List Rectangle} {k l : ℕ}
    (ha : 0 ≤ a) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hA : log (4 + 6 * total γ * a) + B ≤ A) (hl : l ≤ k) :
    (4 + 6 * total γ * a) * exp (B * (1+M)^l) ≤ exp (A * (1+M)^k) := by
  have hlen : 1 ≤ 4 + 6 * total γ * a := by
    linarith [mul_nonneg (total_nonneg γ) ha]
  have hbase : 1 ≤ 1+M := by linarith
  have hlog := log_nonneg hlen
  have he := mul_le_mul_of_nonneg_right hA (pow_nonneg (zero_le_one.trans hbase) k)
  rw [add_mul] at he
  conv_lhs => lhs; rw [← exp_log (zero_lt_one.trans_le hlen)]
  rw [← exp_add]
  exact exp_le_exp.mpr ((add_le_add (le_mul_of_one_le_right hlog (one_le_pow₀ hbase))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hl) hB)).trans he)

/-- The scalar heat input (T2) and the link-level stability data imply the
precise good-event hypothesis used by the main convergence theorem. -/
theorem good {A B M c mismatch y z : ℝ} {γ : List Rectangle}
    (ha : 0 ≤ a) (hm : j ≤ m) (hb : a / 2^j = exp (-y)) (hy : 0 ≤ y)
    (hB : 0 ≤ B) (hA : log (4 + 6 * total γ * a) + B ≤ A)
    (hM : 1 ≤ M) (hsize : M ≤ A * exp (10*z))
    (he : 0 ≤ mismatch) (hT : mismatch ≤ M * exp (-9*y/100))
    (h : ∀ r ∈ γ, (exp (-y))^2 ≤ exp (-y/10) →
      exp (-y/10) * (1+M)^(1000000:ℕ) ≤ c →
      Nonempty (Intervals Φ Ψ U V r a (exp (-y)) (budget (exp (-y)) (exp (-y/10)) mismatch)
        (exp (B * (1+M)^(240000:ℕ))))) :
    Good A c y z |observable Φ (γ.map (Rectangle.onMesh N m)) U -
      observable Ψ (γ.map (Rectangle.onMesh N j)) V| := by
  refine ⟨M, mismatch, hM, hsize, hT, ?_⟩
  intro hl hu
  have hδ := exp_pos (-y/10)
  have hδ' : exp (-y/10) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hy])
  have hb₀ := (exp_pos (-y)).le
  have hε := hb₀.trans (budget_ge hb₀ hδ hδ' he)
  have hboot := bootstrap_of_intervals ha hb₀ hε (fun r hr => h r hr hl hu)
  have hK := absorb_length ha hM hB hA (by decide : (240000:ℕ) ≤ 1000000)
  exact (H2 ha hm hb hδ hδ' he (exp_pos _).le hK hboot).trans (min_le_right _ _)

end KS.FlowTransfer
