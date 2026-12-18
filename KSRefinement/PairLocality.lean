import KSRefinement.PairBox

/-!
# Exponential comparison of roots from a comparison of input derivatives

The number of retained coordinates is controlled at a rate chosen after
the rate of the derivative comparison. There are at most four pairs.
-/
noncomputable section
namespace KS.Shell
open Finset Real Flat
open scoped Classical

variable {I J X Y Z W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {p' : J → W} {z : Z} {z' : W} {R θ η G C D ε : ℝ}
  {anchor : I → X} {anchor' : J → Y} {x : X} {y : Y}
  {q : I → J → Prop} {n d l : ℕ} {v : ℕ → Row I → ℝ} {u : ℕ → Row J → ℝ}

theorem cost_growth (hc : 0 ≤ C) (hn : 0 ≤ D) (hg : D ≤ G * exp (θ/8 * R))
    (ht : 0 ≤ θ) (hr : 0 ≤ R) :
    pairCost C D * exp (-θ*R) ≤ pairCost C G * exp (-(θ/2)*R) := by
  unfold pairCost
  simp only [sum_mul]
  refine sum_le_sum fun _ _ => sum_le_sum fun n hmem => ?_
  rw [mul_assoc,mul_assoc (PairWord.cost _ _)]
  apply mul_le_mul_of_nonneg_left _ (PairWord.cost_nonneg hc _)
  have h6 := mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 6)
  have hG : 0 ≤ G := nonneg_of_mul_nonneg_left (hn.trans hg) (exp_pos _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 (n+1))
    (exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_pow,mul_assoc,← exp_natCast_mul,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have hk : ((n+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast (mem_range.mp hmem)
  linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ θ*R by positivity)]

theorem source_comparison (hv : VertexMatch q (exp (-θ*R)) C v u d) (hc : 0 ≤ C)
    (e : LocalIndex p z R ≃ LocalIndex p' z' R) (hq : ∀ a, q a.val (e a).val)
    (ha : ∀ a, anchor a.val = x ↔ anchor' (e a).val = y) (ht : 0 ≤ θ) (hr : 0 ≤ R)
    (hg : GrowthAt p (θ/8) G) (hd : 0 ≤ D)
    (hs : |loopSource anchor v d x - nearSource anchor p z v R d x| ≤ D * exp (-η*R))
    (hs' : |loopSource anchor' u d y - nearSource anchor' p' z' u R d y| ≤ D * exp (-η*R)) :
    |loopSource anchor v d x - loopSource anchor' u d y| ≤
      (D + pairCost C G + D) * exp (-min η (θ/2) * R) := by
  have hG : 0 ≤ G := (sum_nonneg fun _ _ => (exp_pos _).le).trans (hg z)
  have hn := (near_comparison hv hc (exp_pos _).le e hq ha).trans
    (cost_growth hc (Nat.cast_nonneg _) (card_near hg (by positivity) z R) ht hr)
  have he {a b : ℝ} (hb : 0 ≤ b) (ha : min η (θ/2) ≤ a) :
      b * exp (-a*R) ≤ b * exp (-min η (θ/2)*R) :=
    mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) hr)) hb
  rw [add_mul,add_mul]
  have hu := (abs_sub_le _ _ _).trans (add_le_add (hs.trans (he hd (min_le_left ..)))
    (hn.trans (he (pairCost_nonneg hc hG) (min_le_right ..))))
  rw [abs_sub_comm] at hs'
  exact (abs_sub_le _ _ _).trans (add_le_add hu (hs'.trans (he hd (min_le_left ..))))

/-- Comparison of the corresponding partial derivatives, with no conditions
on the coordinates outside the two boxes. -/
def TensorMatch (q : I → J → Prop) (ε C : ℝ) (v : ℕ → Row I → ℝ) (u : ℕ → Row J → ℝ)
    (d : ℕ) :=
  ∀ m < d, ∀ n : ℕ, 0 < n → n ≤ 2*(d-m) → ∀ w : Fin n → I, ∀ w' : Fin n → J,
    (∀ a, q (w a) (w' a)) →
    |coordinateValue (v m) w 0 - coordinateValue (u m) w' 0| ≤ C * ε

private theorem jet_of_coordinate {F : Row I → ℝ} {H : Row J → ℝ} {r : ℕ}
    (hf : ContDiff ℝ l F) (hh : ContDiff ℝ l H)
    (ha : ∀ j : ℕ, 0 < j → j ≤ l → ∀ w : Fin j → I, ∀ w' : Fin j → J,
      (∀ a, q (w a) (w' a)) → ValueMatch ε (coordinateValue F w 0) (coordinateValue H w' 0) C)
    {w : Fin n → I} {w' : Fin n → J} (hq : ∀ a, q (w a) (w' a))
    (hn : 0 < n) (hl : n+r ≤ l)
    (ht : RegularTest r (coordinateValue F w)) (ht' : RegularTest r (coordinateValue H w')) :
    JetMatch q ε r (coordinateValue F w) (coordinateValue H w') C := by
  induction r generalizing n with
  | zero => exact ⟨ht,ht',ha n hn (by omega) w w' hq⟩
  | succ r ih =>
    refine ⟨ht,ht',ha n hn (by omega) w w' hq,fun i j hij => ?_⟩
    have he := (coordinate_diff (hf.of_le (by exact_mod_cast (by omega : n+1 ≤ l))) w).2 i
    have he' := (coordinate_diff (hh.of_le (by exact_mod_cast (by omega : n+1 ≤ l))) w').2 j
    have ht₁ := ht.part i
    have ht₂ := ht'.part j
    rw [he] at ht₁
    rw [he'] at ht₂
    rw [he,he']
    refine ih (fun a => ?_) (by omega) (by omega) ht₁ ht₂
    cases a using Fin.cases with
    | zero => exact hij
    | succ a => exact hq a

def TensorBound (v : ℕ → Row I → ℝ) (C : ℝ) :=
  ∀ j ∈ range 5, ∀ n : ℕ, 0 < n → n ≤ 10 → ∀ w : Fin n → I,
    |coordinateValue (v j) w 0| ≤ C

theorem TensorMatch.vertex (h : TensorMatch q ε C v u d) (hd : d ≤ 4)
    (hf : ∀ j ∈ range 5, ContDiff ℝ 10 (v j)) (hg : ∀ j ∈ range 5, ContDiff ℝ 10 (u j))
    (ht : ∀ j ∈ range 5, RegularTest 10 (v j)) (ht' : ∀ j ∈ range 5, RegularTest 10 (u j))
    (hb : TensorBound v D) (hb' : TensorBound u D) (he : 0 ≤ ε) :
    VertexMatch q ε (max C D) v u d := by
  intro m hm i j hij
  have h₁ : m ∈ range 5 := mem_range.mpr (by omega)
  let l := 2*(d-m)
  have hl : (l:WithTop ℕ∞) ≤ 10 := by exact_mod_cast (by unfold l; omega : l ≤ 10)
  have ha (n : ℕ) (hn : 0 < n) (hl' : n ≤ l) (w : Fin n → I) (w' : Fin n → J)
      (hw : ∀ a, q (w a) (w' a)) :
      ValueMatch ε (coordinateValue (v m) w 0) (coordinateValue (u m) w' 0) (max C D) :=
    ⟨(hb m h₁ n hn (by unfold l at hl'; omega) w).trans (le_max_right ..),
      (hb' m h₁ n hn (by unfold l at hl'; omega) w').trans (le_max_right ..),
      (h m hm n hn hl' w w' hw).trans (mul_le_mul_of_nonneg_right (le_max_left ..) he)⟩
  have hh := jet_of_coordinate (r := 2*(d-m)-1) ((hf m h₁).of_le hl) ((hg m h₁).of_le hl)
    ha (w := fun _ : Fin 1 => i) (w' := fun _ => j) (fun _ => hij) one_pos
      (by unfold l; omega)
      (by rw [coordinate_one]; exact ((ht m h₁).part i).lower (by omega))
      (by rw [coordinate_one]; exact ((ht' m h₁).part j).lower (by omega))
  rwa [coordinate_one,coordinate_one] at hh

end KS.Shell
