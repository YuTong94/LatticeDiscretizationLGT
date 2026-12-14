import KSRefinement.Homogeneous
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Polarization of real symmetric Taylor forms

Freeze an arbitrary set of slots. Differentiate in the common argument
of all unfilled slots. By symmetry each of their contributions is the
same. This induction includes repeated directions and the empty list.
-/

noncomputable section
namespace KS.Envelope.Form
open Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F G : Form E k}

def Symm (F : Form E k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), F (v ∘ σ) = F v

theorem Symm.sub (h : F.Symm) (h' : G.Symm) : (F-G).Symm := by
  intro σ v
  simp only [ContinuousMultilinearMap.sub_apply,h σ v,h' σ v]

private def fill (s : Finset (Fin k)) (x : Fin k → E) (v : E) (i : Fin k) :=
  if i ∈ s then x i else v

private theorem mixed (hs : F.Symm) (hz : ∀ v, F.diag v = 0) (x : Fin k → E)
    (s : Finset (Fin k)) (v : E) : F (fill s x v) = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => rw [show fill ∅ x v = fun _ => v by funext j; simp [fill]]; exact hz v
  | @insert i s hi ih =>
    let m := fill s x v
    let w (j : Fin k) := if j ∈ s then (0:E) else x i
    let z (t : ℝ) := m + t • w
    have he : F ∘ z = fun _ => 0 := by
      funext t
      change F (z t) = 0
      rw [show z t = fill s x (v + t • x i) from by
        funext j
        by_cases hj : j ∈ s <;> simp [z,m,fill,w,hj]]
      exact ih _
    have hd : HasDerivAt z w 0 := by
      simpa [z] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add m
    have hd' := (F.hasFDerivAt (z 0)).comp_hasDerivAt 0 hd
    rw [he,show z 0 = m from by simp [z]] at hd'
    have hsum := hd'.unique (hasDerivAt_const _ (0:ℝ))
    rw [ContinuousMultilinearMap.linearDeriv_apply] at hsum
    let a := F (fill (insert i s) x v)
    have hh (j : Fin k) : F (Function.update m j (w j)) = if j ∉ s then a else 0 := by
      by_cases hj : j ∈ s
      · rw [if_neg (not_not.mpr hj)]
        exact F.map_coord_zero j (by simp [w,hj])
      rw [if_pos hj]
      have hm : Function.update m j (w j) = fill (insert i s) x v ∘ Equiv.swap i j := by
        funext l
        by_cases hl : l = j
        · subst l
          simp [fill,w,hj]
        rw [Function.update_of_ne hl,Function.comp_apply]
        by_cases hli : l = i
        · subst l
          simp [m,fill,hi,hj,Ne.symm hl]
        rw [Equiv.swap_apply_of_ne_of_ne hli hl]
        simp [m,fill,hli]
      rw [hm,hs]
    simp_rw [hh] at hsum
    rw [← sum_filter,sum_const,nsmul_eq_mul] at hsum
    have hp : 0 < #{j | j ∉ s} := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact (mul_eq_zero.mp hsum).resolve_left (by positivity)

theorem Symm.zero (hs : F.Symm) (hz : ∀ v, F.diag v = 0) : F = 0 := by
  ext x
  have h := mixed hs hz x univ 0
  rw [show fill univ x 0 = x by funext j; simp [fill]] at h
  exact h

theorem Symm.ext (hs : F.Symm) (ht : G.Symm) (h : ∀ v, F.diag v = G.diag v) : F = G := by
  exact sub_eq_zero.mp ((hs.sub ht).zero fun v => sub_eq_zero.mpr (h v))

end KS.Envelope.Form
