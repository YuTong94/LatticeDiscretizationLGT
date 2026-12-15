import KSRefinement.MaximalPath

/-!
# From individual times to the full interval

At moment order 2m a gain of the squared length in both input
estimates pays for one time derivative of the weighted power.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Filter
variable {N : ℕ} [NeZero N] {p t u : ℝ}

def maxTime (N : ℕ) (p : ℝ) (A : ℝ → Ω → ℝ) (x : Ω) :=
  peak (fun t => length N t ^ p * A t x)

def timeCost (k : ℕ) : ℝ := 4 + 4*k

theorem timeCost_pos (k : ℕ) : 0 < timeCost k := by unfold timeCost; positivity

omit [MeasurableSpace Ω] in
theorem maxTime_continuous [TopologicalSpace Ω] {A : ℝ → Ω → ℝ}
    (N : ℕ) (hp : 0 ≤ p) (ha : Continuous (fun z : ℝ × Ω => A z.1 z.2)) :
    Continuous (maxTime N p A) := by
  exact peak_continuous (f := fun t x => length N t ^ p * A t x)
    (((weight_continuous N hp).comp continuous_fst).mul ha)

omit [MeasurableSpace Ω] in
theorem maxTime_attains {F : ℝ → Ω → I → ℝ} {A : ℝ → Ω → ℝ}
    (N : ℕ) [NeZero N] (hp : 0 ≤ p) (x : Ω) (ha : Continuous (fun t => A t x))
    (h : ∀ t ∈ Icc (0:ℝ) 1, Attains (F t x) (A t x)) :
    Attains (fun z : unitInterval × I => length N z.1 ^ p * F z.1 x z.2) (maxTime N p A x) :=
  Attains.interval (F := fun t i => length N t ^ p * F t x i)
    ((weight_continuous N hp).mul ha)
    (fun t ht => (h t ht).scale (Real.rpow_nonneg (length_pos N ht.1).le _))

theorem velocity_bound {A D : Ω → ℝ} (ht : 0 ≤ t)
    (ha : MeanBound μ (fun x => (length N t ^ p * A x) ^ k) (b * length N t ^ 2))
    (hd : MeanBound μ (fun x => (length N t ^ p * length N t ^ 2 * D x) ^ k)
      (b * length N t ^ 2)) :
    MeanBound μ (fun x => velocity N k p t (A x) (D x)) (4*k*b) := by
  have hs := length_pos N ht
  have h := ((((ha.scale (show 0 ≤ (3:ℝ) by norm_num)).add hd).scale
    (Nat.cast_nonneg (α := ℝ) k)).divide (sq_nonneg (length N t)))
  simp only [velocity,squared_eq N ht,growth]
  apply h.mono
  rw [div_le_iff₀ (by positivity)]
  apply le_of_eq
  ring

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [SFinite μ]

theorem time_bound {F G : ℝ → Ω → I → ℝ} {A D : ℝ → Ω → ℝ}
    (hm : 0 < m) (hp : 0 ≤ p) (hp' : p ≤ 4)
    (hc : Continuous (fun z : ℝ × Ω => A z.1 z.2))
    (hd : Continuous (fun z : ℝ × Ω => D z.1 z.2))
    (hf : ∀ x i, Continuous (fun t => F t x i))
    (hg : ∀ x i, Continuous (fun t => G t x i))
    (hder : ∀ t ∈ Icc (0:ℝ) 1, ∀ x i, HasDerivAt (fun u => F u x i) (G t x i) t)
    (hF : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Attains (F t x) (A t x))
    (hG : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Attains (G t x) (D t x))
    (ha : ∀ t ∈ Icc (0:ℝ) 1, MeanBound μ
      (fun x => (length N t ^ p * A t x) ^ (2*m)) (b * length N t ^ 2))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, MeanBound μ
      (fun x => (length N t ^ p * length N t ^ 2 * D t x) ^ (2*m)) (b * length N t ^ 2)) :
    MeanBound μ (fun x => maxTime N p A x ^ (2*m)) (timeCost (2*m) * b) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ := ha 0 h₀
  have h₂ := MeanBound.integral (F := fun t x => velocity N (2*m) p t (A t x) (D t x))
    (velocity_continuous N (2*m) hp continuous_fst hc hd)
    (fun t ht => velocity_bound ht.1 (ha _ ht) (hb _ ht))
  have hn : 0 ≤ b := nonneg_of_mul_nonneg_left h₁.nonneg (pow_pos (length_pos N h₀.1) _)
  have h₃ : b * length N 0^2 + 4*((2*m:ℕ):ℝ)*b ≤ timeCost (2*m)*b := by
    rw [timeCost,add_mul]
    refine add_le_add ?_ le_rfl
    have h := pow_le_pow_left₀ (length_pos N h₀.1).le (length_le_two N h₀.1 h₀.2) 2
    nlinarith only [mul_le_mul_of_nonneg_left h hn]
  refine ((h₁.add h₂).mono h₃).major ((maxTime_continuous N hp hc).measurable.pow_const _)
    (fun x => pow_nn _ _) ?_
  intro x
  have hA : Continuous (fun t => A t x) := hc.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hD : Continuous (fun t => D t x) := hd.comp (continuous_id.prodMk (continuous_const (y := x)))
  obtain ⟨⟨t,i⟩,hi⟩ := (maxTime_attains (A := A) (F := F) N hp x hA (fun t ht => hF t ht x)).eq
  rw [← hi,pow_abs]
  refine (weighted_path N (k := 2*m) (by positivity) hp hp' (hf x i) (hg x i) hA hD
    (fun u hu => hder _ hu x i) (fun u hu => (hF _ hu x).le _)
    (fun u hu => (hG _ hu x).le _) t.property).trans ?_
  refine add_le_add ?_ le_rfl
  rw [← pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (((hF 0 h₀ x).scale
    (Real.rpow_nonneg (length_pos N h₀.1).le p)).le i) _

end KS.Maximal
