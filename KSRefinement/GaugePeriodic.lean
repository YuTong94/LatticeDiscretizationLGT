import KSRefinement.GaugePasting

/-!
# A global gauge at the curvature scale

After three extensions every edge is controlled. The bound is absolute
and remains valid for periodic links with arbitrary winding holonomies.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}
open Grid Binary
variable {N T k : ℕ} {U : Links} {g : Frame} {F : Fill}

theorem skeleton_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → ∀ δ : ℝ, 0 ≤ δ → s^2*δ ≤ 1 →
      ∀ D : Tiling, D.Uniform s → ∀ p, D.Periodic p → ∀ U,
        Wrapped p U → Axial.Regular δ U →
        ∃ g, Cyclic p g ∧ Small g U (D.skeleton k) (A/s) := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,fun s _ δ _ _ D _ p _ U _ _ => ⟨fun _ => 1,fun _ _ _ => rfl,?_⟩⟩
    intro x hx i hy
    change D.dim x ≤ 0 at hx
    change D.dim (step x i) ≤ 0 at hy
    obtain ⟨z,hz,h,_⟩ := D.contains_edge x i
    rcases hz with rfl|rfl <;> omega
  | succ k ih =>
    obtain ⟨A,ha,h⟩ := ih
    obtain ⟨B,hab,hb⟩ := fill_cell ha
    refine ⟨B,ha.trans hab,fun s hs δ hδ hd D hD p hp U hu hr => ?_⟩
    obtain ⟨g,hg,hg'⟩ := h s hs δ hδ hd D hD p hp U hu hr
    obtain ⟨F,hF⟩ := hb s hs δ hδ hd
    exact ⟨D.advance k F U g,hp.advance_period hu hg k F,
      Tiling.advance_small hF hD hr hg' hs hab⟩

theorem periodic_cells :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 ≤ δ → ∀ ℓ : ℕ, 2 ≤ ℓ → (ℓ:ℝ)^2*δ ≤ 1 →
      ∀ p : Sides, (∀ i, ℓ ≤ p i) → ∀ U, Wrapped p U → Axial.Regular δ U →
        ∃ g, Cyclic p g ∧ ∀ e, gap (Axial.gauge g U e) ≤ A/ℓ := by
  obtain ⟨A,ha,h⟩ := skeleton_bound 3
  refine ⟨A,ha,fun δ hδ ℓ hl hd p hm U hu hr => ?_⟩
  let D : Tiling := ⟨fun i => ⟨ℓ,p i,by exact_mod_cast hl,by exact_mod_cast hm i⟩⟩
  have hs : 0 < (ℓ:ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have he : D.Uniform ℓ := fun i => Int.cast_natCast _
  obtain ⟨g,hg,hg'⟩ := h ℓ hs δ hδ hd D he p (fun _ => rfl) U hu hr
  exact ⟨g,hg,fun e => hg' _ (D.dim_le e.1) e.2 (D.dim_le _)⟩

private theorem choose_mesh {n : ℕ} (hn : 0 < n) (hd : 0 ≤ δ)
    (hsmall : Real.sqrt δ + 1/n ≤ 1/2) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ n ∧ (ℓ:ℝ)^2*δ ≤ 1 ∧
      1 ≤ 2*ℓ*(Real.sqrt δ + 1/n) := by
  let ε := Real.sqrt δ + 1/n
  have he : 0 < ε := by unfold ε; positivity
  have hl : 2 ≤ 1/ε := (le_div_iff₀ he).mpr (by unfold ε; linarith)
  let ℓ := ⌊1/ε⌋₊
  have hlo : 2 ≤ ℓ := Nat.le_floor (by push_cast; exact hl)
  have hhi : (ℓ:ℝ) * ε ≤ 1 := (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  have hb : (ℓ:ℝ) * Real.sqrt δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(n:ℝ)))
      (Nat.cast_nonneg _)).trans hhi
  have hc := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one (1/ε))
  refine ⟨ℓ,hlo,?_,?_,?_⟩
  · have hh : (ℓ:ℝ) * (1/n) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg δ))
        (Nat.cast_nonneg _)).trans hhi
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul] at hh
    exact_mod_cast hh
  · rw [← Real.sq_sqrt hd,← mul_pow]
    exact pow_le_one₀ (by positivity) hb
  change 1 ≤ 2*(ℓ:ℝ)*ε
  change 1 < ((ℓ:ℝ)+1)*ε at hc
  linarith [mul_le_mul_of_nonneg_right (show 1 ≤ (ℓ:ℝ) by exact_mod_cast (by omega : 1 ≤ ℓ)) he.le]

theorem small_box :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Sides, ∀ n : ℕ, 0 < n → (∀ i, n ≤ p i) → ∀ δ : ℝ, 0 ≤ δ →
      ∀ U, Wrapped p U → Axial.Regular δ U →
        ∃ g, Cyclic p g ∧ ∀ e, gap (Axial.gauge g U e) ≤
          C * (Real.sqrt δ + 1/n) := by
  obtain ⟨A,ha,h⟩ := periodic_cells
  refine ⟨2*A+4,by positivity,fun p n hm hn δ hd U hu hr => ?_⟩
  let ε := Real.sqrt δ + 1/n
  have he : 0 < ε := by unfold ε; positivity
  by_cases hs : ε ≤ 1/2
  · obtain ⟨ℓ,hl,hl',hd',he'⟩ := choose_mesh hm hd hs
    obtain ⟨g,hg,hg'⟩ := h δ hd ℓ hl hd' p (fun i => hl'.trans (hn i)) U hu hr
    refine ⟨g,hg,fun e => (hg' e).trans ?_⟩
    have hp : 0 < (ℓ:ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    change 1 ≤ 2*(ℓ:ℝ)*ε at he'
    change A/(ℓ:ℝ) ≤ (2*A+4)*ε
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left he' ha,mul_pos hp he]
  refine ⟨fun _ => 1,fun _ _ _ => rfl,fun e => ?_⟩
  have h₂ := dist_two (Axial.gauge (fun _ => 1) U e) 1
  rw [dist_gap,inv_one,mul_one] at h₂
  apply h₂.trans
  change 2 ≤ (2*A+4)*ε
  apply le_trans _ (mul_le_mul_of_nonneg_left (not_le.mp hs).le (by positivity : 0 ≤ 2*A+4))
  linarith

/-- Specialization to the spacetime periods of the physical model. -/
theorem small_gauge :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, 0 < N → 0 < T → ∀ δ : ℝ, 0 ≤ δ →
      ∀ U, Repeats N T U → Axial.Regular δ U →
        ∃ g, Period N T g ∧ ∀ e, gap (Axial.gauge g U e) ≤
          C * (Real.sqrt δ + 1/(min N T:ℕ)) := by
  obtain ⟨C,hc,h⟩ := small_box
  refine ⟨C,hc,fun N T hn ht δ hd U hu hr => ?_⟩
  have hm (i) : min N T ≤ Grid.length N T i := by
    unfold Grid.length
    split
    · exact min_le_right ..
    exact min_le_left ..
  obtain ⟨g,hg,hg'⟩ := h _ _ (lt_min hn ht) hm δ hd U
    (fun x y he => hu x y (mod_site.mpr he)) hr
  exact ⟨g,fun x y he => hg _ _ (mod_site.mp he),hg'⟩

end KS.Gauge
