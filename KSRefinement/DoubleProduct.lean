import KSRefinement.DoubleTime
import KSRefinement.SpatialMixed

/-!
# Two-time maximal inequality for signed heat products

One total spatial difference is distributed over the factors.
The inner time derivative gives four terms with three differences.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]
variable {F : Ω → Field N} {l : List (Vertex N)} {u α p s : ℝ} {d : ℕ}
variable {U V v w : ℝ} {i j : Bool}
variable {G : Ω → SpatialHeat.Field N} {a₁ a₂ : List (Vertex N)}

structure Products (μ : Measure Ω) (k : ℕ) (F G : Ω → SpatialHeat.Field N) (b : ℝ) :
    Prop where
  cost : 0 ≤ b
  bounds : ∀ (l d : List (Vertex N)), Steps l → Steps d → ∀ i : Bool,
    l.length + d.length = 1 + (if i then 2 else 0) →
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    OuterBounds μ k (mixed l d F G u)
      (price b (length N u) (length N v) / jump i (length N u)) v

theorem Products.jet (h : Products μ k F G b) (hk : 0 < k)
    (h₁ : Steps a₁) (h₂ : Steps a₂) (hn : a₁.length + a₂.length = 1)
    (i : Bool) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    OuterBounds μ k (mixedJet a₁ a₂ F G i u)
      (price (16*b) (length N u) (length N v) / jump i (length N u)) v := by
  intro l hl hd z
  cases i with
  | false =>
    have hh := h.bounds _ _ h₁ h₂ false hn _ hu _ hv l hl hd z
    apply hh.mono
    have ha := (attenuation_pos (length_pos N hu.1) (length_pos N hv.1)).le
    have hb := h.cost
    have hp := length_pos N hv.1
    unfold price jump
    simp only [Bool.false_eq_true,ite_false,div_one]
    gcongr
    linarith
  | true =>
    have he (a : Fin 2) := h.bounds _ _ (h₁.second a) h₂ true
      (by simp only [second,List.length_cons,ite_true]; omega) _ hu _ hv l hl hd z
    have hf (a : Fin 2) := h.bounds _ _ h₁ (h₂.second a) true
      (by simp only [second,List.length_cons,ite_true]; omega) _ hu _ hv l hl hd z
    have hh := (((he 0).add (he 1) hk).add ((hf 0).add (hf 1) hk) hk).neg
    simp only [mixedJet_true,map_neg,map_add,Pi.neg_apply,Pi.add_apply]
    refine hh.mono ?_
    unfold price
    apply le_of_eq
    ring

theorem Products.data [TopologicalSpace Ω] (h : Products μ k F G b)
    (hk : 0 < k) (hc : Continuous F) (hd : Continuous G)
    (h₁ : Steps a₁) (h₂ : Steps a₂) (hn : a₁.length + a₂.length = 1) :
    DoubleData μ k (mixedJet a₁ a₂ F G) (16*b) :=
  ⟨mul_nonneg (by norm_num) h.cost,mixedJet_cont _ _ hc hd,mixedJet_deriv _ _ _ _,
    fun i _ hu _ hv => h.jet hk h₁ h₂ hn i hu hv⟩

end KS.Maximal
