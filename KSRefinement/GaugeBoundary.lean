import KSRefinement.GaugePacking

/-!
# Boundary covers on rectangular cells

Translate the lower vertex to zero and allow collapsed coordinates.
Only two coordinates need to be binned on any face. The omitted
radius depends on the rescaled Lipschitz constant alone.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}

def Shape (s : ℝ) (b : Site) :=
  ∀ i, b i = 0 ∨ s ≤ (b i:ℝ) ∧ (b i:ℝ) ≤ 2*s

def rim (b : Site) : Set Site :=
  {x | x ∈ Set.Icc 0 b ∧ ∃ i, 0 < b i ∧ (x i = 0 ∨ x i = b i)}

abbrev Label (K : ℕ) := Fin 3 × Bool × (Fin 2 → Fin (K+1))

def Covers (b : Site) (r : ℝ) (j : Label K) (x : Site) : Prop :=
  x j.1 = (if j.2.1 then b j.1 else 0) ∧
  ∀ k, ((j.2.2 k).val:ℝ)*r ≤ x (j.1.succAbove k) ∧
    (x (j.1.succAbove k):ℝ) < ((j.2.2 k).val+1:ℝ)*r

theorem Shape.label (hb : Shape s b) (hs : 0 < s) (hK : 0 < K) (hx : x ∈ rim b) :
    ∃ j : Label K, Covers b (2*s/K) j x := by
  let r := 2*s/K
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨⟨hl,hu⟩,i,_,hi⟩ := hx
  have hh (k : Fin 2) : ∃ v : Fin (K+1), (v.val:ℝ)*r ≤ x (i.succAbove k) ∧
      (x (i.succAbove k):ℝ) < (v.val+1:ℝ)*r := by
    let a : ℝ := x (i.succAbove k)
    have ha : 0 ≤ a := by dsimp [a]; exact_mod_cast (show 0 ≤ x (i.succAbove k) from hl _)
    have hu' : a ≤ 2*s := by
      apply le_trans (show a ≤ (b (i.succAbove k):ℝ) by dsimp [a]; exact_mod_cast hu (i.succAbove k))
      rcases hb _ with he|h
      · rw [he,Int.cast_zero]; positivity
      exact h.2
    have hk : a/r ≤ K := by
      rw [div_le_iff₀ hr,show (K:ℝ) * r = 2*s by unfold r; field_simp]
      exact hu'
    exact ⟨⟨⌊a/r⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le hk)⟩,
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ha hr.le)),
      (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
  choose j hj using hh
  rcases hi with hi|hi
  · exact ⟨⟨i,false,j⟩,hi,hj⟩
  · exact ⟨⟨i,true,j⟩,hi,hj⟩

theorem Covers.close {r : ℝ} {j : Label K} (hx : Covers b r j x) (hy : Covers b r j y)
    (hr : 0 ≤ r) : dist x y ≤ r := by
  apply (dist_pi_le_iff hr).mpr
  intro i
  by_cases hi : i = j.1
  · rw [hi,hx.1,hy.1,dist_self]; exact hr
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
  rw [Int.dist_eq]
  obtain ⟨hx₁,hx₂⟩ := hx.2 k
  obtain ⟨hy₁,hy₂⟩ := hy.2 k
  rw [add_mul,one_mul] at hx₂ hy₂
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem Shape.net (hb : Shape s b) (hs : 0 < s) (hK : 0 < K) (f : Site → Q)
    (hf : ∀ x ∈ rim b, ∀ y ∈ rim b, dist (f x) (f y) ≤ A/s * dist x y) (ha : 0 ≤ A) :
    ∃ q : Label K → Q, ∀ x ∈ rim b, ∃ j, dist (f x) (q j) ≤ 2*A/K := by
  have hn (j : Label K) : ∃ v : Q, ∀ x ∈ rim b, Covers b (2*s/K) j x →
      dist (f x) v ≤ 2*A/K := by
    by_cases h : ∃ y ∈ rim b, Covers b (2*s/K) j y
    · obtain ⟨y,hy,hh⟩ := h
      refine ⟨f y,fun x hx h' => (hf x hx y hy).trans ?_⟩
      apply (mul_le_mul_of_nonneg_left (h'.close hh (by positivity)) (div_nonneg ha hs.le)).trans_eq
      field_simp
    exact ⟨0,fun x hx h' => (h ⟨x,hx,h'⟩).elim⟩
  choose q hq using hn
  refine ⟨q,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := hb.label hs hK hx
  exact ⟨j,hq j x hx hj⟩

theorem packing_scale (A : ℝ) :
    ∃ m K : ℕ, 0 < m ∧ 0 < K ∧ 2*A/K ≤ 1/(8*(m:ℝ)) ∧
      Fintype.card (Label K) < Fintype.card (Sample m) := by
  let L := ⌈16*A⌉₊+1
  let m := 6*(L+1)^2+1
  have hl : 0 < L := Nat.succ_pos _
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m,L*m,hm,mul_pos hl hm,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,Nat.cast_mul]
    have hh : 16*A ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m)]
  · simp only [Label,Sample,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
    have ha : L*m+1 ≤ (L+1)*m := by rw [add_mul L 1 m,one_mul]; exact Nat.add_le_add_left hm _
    calc
      _ ≤ 3*(2*((L+1)*m)^2) := by gcongr
      _ = 6*(L+1)^2*m^2 := by ring
      _ < m*m^2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ = _ := by ring

theorem boundary_pole (ha : 0 ≤ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → ∀ b, Shape s b → ∀ f : Site → Q,
      (∀ x ∈ rim b, ∀ y ∈ rim b, dist (f x) (f y) ≤ A/s * dist x y) →
      ∃ p : Q, ‖p‖ = 1 ∧ ∀ x ∈ rim b, ε ≤ dist p (f x) := by
  obtain ⟨m,K,hm,hK,he,hcard⟩ := packing_scale A
  refine ⟨1/(8*(m:ℝ)),by positivity,fun s hs b hb f hf => ?_⟩
  obtain ⟨q,hq⟩ := hb.net hs hK f hf ha
  have hn (x) (hx : x ∈ rim b) : ∃ j, dist (f x) (q j) ≤ 1/(8*(m:ℝ)) := by
    obtain ⟨j,hj⟩ := hq x hx
    exact ⟨j,hj.trans he⟩
  obtain ⟨i,hi⟩ := omitted_pole (rim b) f sample q hn sample_separated hcard
  exact ⟨sample i,sample_unit i,hi⟩


/-- A common chordal extension constant for all admissible rectangular cells,
including intervals and faces, independent of the lattice and its aspect. -/
theorem extend_rim (ha : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s → ∀ b, Shape s b → ∀ f : Frame,
      (∀ x ∈ rim b, ∀ y ∈ rim b, dist (f x) (f y) ≤ A/s * dist x y) →
      ∃ g : Frame, Set.EqOn f g (rim b) ∧ ∀ x y, dist (g x) (g y) ≤ B/s * dist x y := by
  obtain ⟨ε,hε,he⟩ := boundary_pole ha
  refine ⟨8 * (lipschitzExtensionConstant Q : ℝ) * (1 / ε^2) * A,by positivity,
    fun s hs b hb f hf => ?_⟩
  let F : Site → Q := fun x => f x
  have hd : ∀ x ∈ rim b, ∀ y ∈ rim b, dist (F x) (F y) ≤ A/s * dist x y := hf
  obtain ⟨p,hp,hh⟩ := he s hs b hb F hd
  have hl : LipschitzOnWith (⟨A/s,div_nonneg ha hs.le⟩ : ℝ≥0) F (rim b) :=
    LipschitzOnWith.of_dist_le_mul hd
  obtain ⟨G,hg,hu,h⟩ := extend_sphere hp (fun x _ => unit_norm (f x)) hε hh hl
  refine ⟨fun x => unitElement (hu x),fun _ hx => Subtype.ext (hg hx),fun x y => ?_⟩
  change dist (G x) (G y) ≤ _
  apply (h x y).trans_eq
  change 8 * (lipschitzExtensionConstant Q : ℝ) * (1 / ε ^ 2) * (A/s) * dist x y = _
  ring

end KS.Gauge
