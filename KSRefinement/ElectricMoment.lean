import KSRefinement.HeatEvents

/-!
# Determination of the free semigroup by the polynomial moments

Only scalar derivatives on individual monomials are needed. At degree
d the forcing terms are determined by degrees below d.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real Set Topology

variable {N : ℕ} [NeZero N] {G t : ℝ} {hG : 0 < G}

def wordCF (w : Word N) : CF N := ⟨mon w,cont_mon w⟩

def energyCF (G : ℝ) (w : Word N) : CF N :=
  ⟨electric G (mon w),cont (electric_mem (mon_mem le_rfl) G)⟩

theorem electric_graph {d : ℕ} {f : Wave N} (hf : f ∈ space N d) (G : ℝ) :
    Graph G 0 ⟨f,cont hf⟩ ⟨electric G f,cont (electric_mem hf G)⟩ := by
  refine ⟨domain hf,?_⟩
  funext U
  change H G 0 f U = electric G f U
  simp [electric_apply,H,potential]

def ElectricMoments (G : ℝ) (M : ℝ → CF N →L[ℂ] ℂ) :=
  ∀ (w : Word N) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s => M s (wordCF w)) (-(M t (energyCF G w))) (Ici 0) t

namespace ElectricMoments
variable {M L : ℝ → CF N →L[ℂ] ℂ}

theorem sub (h : ElectricMoments G M) (k : ElectricMoments G L) :
    ElectricMoments G (M-L) := by
  intro w t ht
  simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,neg_sub_neg,neg_sub] using
    (h w t ht).sub (k w t ht)

private theorem scalar {u : ℝ → ℂ} {r : ℝ} (h₀ : u 0 = 0)
    (h : ∀ s, 0 ≤ s → HasDerivWithinAt u (-((r:ℂ)*u s)) (Ici 0) s) (ht : 0 ≤ t) :
    u t = 0 := by
  let f := fun s : ℝ => (exp (s*r):ℂ) * u s
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : HasDerivWithinAt f 0 (Ici 0) s := by
    have d := (((hasDerivAt_id' s).mul_const r).exp.ofReal_comp).hasDerivWithinAt (s := Ici 0)
    apply (d.mul (h s hs)).congr_deriv
    simp only [Complex.ofReal_mul, one_mul]
    ring
  have he : f t = f 0 := by
    refine (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hd s hs).differentiableWithinAt) ?_ ht left_mem_Ici
    intro s hs
    rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ _ hs)]
    ext
    simp
  simp only [f,h₀,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')

omit [NeZero N] in
theorem span {d : ℕ} {L : CF N →L[ℂ] ℂ}
    (h : ∀ w : Word N, w.length ≤ d → L (wordCF w) = 0)
    {f : Wave N} (hf : f ∈ space N d) : L ⟨f,cont hf⟩ = 0 := by
  induction hf using induction with
  | word w hw => exact h w hw
  | zero => exact map_zero L
  | add f g hf hg h₁ h₂ =>
    change L (⟨f,cont hf⟩ + ⟨g,cont hg⟩) = 0
    rw [map_add,h₁,h₂,zero_add]
  | smul c f hf h₁ =>
    change L (c • ⟨f,cont hf⟩) = 0
    rw [map_smul,h₁,smul_zero]

theorem word_zero (h : ElectricMoments G M) (hz : M 0 = 0)
    (w : Word N) (ht : 0 ≤ t) : M t (wordCF w) = 0 := by
  induction w using WellFounded.induction (measure List.length).wf generalizing t with
  | h w ih =>
    apply scalar (u := fun s => M s (wordCF w)) (r := cost G w) (by simp [hz]) _ ht
    intro s hs
    apply (h w s hs).congr_deriv
    congr 1
    have he : M s (energyCF G w - (cost G w : ℂ) • wordCF w) = 0 := by
      cases w with
      | nil =>
        have he : energyCF G ([] : Word N) = 0 := ContinuousMap.ext fun U =>
          congrFun (electric_const G 1) U
        simp [he,cost,hits,weight]
      | cons l w =>
        exact span (fun v hv => ih v (show v.length < (l::w).length by
          simp only [List.length_cons,Nat.add_sub_cancel] at hv ⊢; omega) hs) (leading _ _)
    rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul] at he
    exact he

theorem unique (h : ElectricMoments G M) (k : ElectricMoments G L)
    (hz : M 0 = L 0) (ht : 0 ≤ t) : M t = L t := by
  apply sub_eq_zero.mp
  change (M-L) t = 0
  apply ContinuousLinearMap.ext
  intro f
  refine closure_minimal ?_ (isClosed_eq ((M-L) t).continuous
    (0 : CF N →L[ℂ] ℂ).continuous) (dense_algebra N f)
  rintro g ⟨d,hg⟩
  exact span (fun w _ => (h.sub k).word_zero (by rw [Pi.sub_apply,hz,sub_self]) w ht) hg

end ElectricMoments
end KS.Hamiltonian.Poly
