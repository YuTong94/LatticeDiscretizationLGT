import KSRefinement.SlabSchedule
import KSRefinement.ClusterMaps

/-!
# Nonlinear source estimates for fixed expressions

A rule at input degree d may inspect any strictly earlier entry. The
cutoff argument is a dyadic logarithm. The estimate for a product uses
a telescoping difference on a common bounded ball of earlier entries.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted

theorem Schedule.nonneg (S : Schedule) (m : ℕ) : 0 ≤ (rate S.s)^m :=
  pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _

namespace Local
variable {S : Schedule} {d : Degree 5} {E F H : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup H]
  {f g : Rule d E}

theorem fixed (S : Schedule) (d : Degree 5) (x : E) :
    Local S (d := d) (fun _ _ => x) := by
  constructor
  · exact ⟨‖x‖,0,norm_nonneg _,fun _ _ _ _ _ => by rw [pow_zero,mul_one]⟩
  exact fun _ _ => ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ _ _ => by rw [sub_self,norm_zero,zero_mul]⟩

theorem argument (S : Schedule) (e : {e : Degree 5 // e.Earlier d}) :
    Local S (d := d) (fun _ z => z e) := by
  constructor
  · refine ⟨1,1,zero_le_one,fun _ _ R _ hz => ?_⟩
    rw [one_mul,pow_one]
    exact (hz e).trans (le_add_of_nonneg_left zero_le_one)
  refine fun _ _ => ⟨1,zero_le_one,fun _ _ m _ _ _ _ _ _ hc => ?_⟩
  rw [one_mul]
  exact (hc e).trans (le_add_of_nonneg_right (S.nonneg m))

theorem ball (hf : Local S f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i (z : Earlier d), (∀ e, ‖z e‖ ≤ R) → ‖f i z‖ ≤ B := by
  obtain ⟨A,k,ha,h⟩ := hf.envelope
  exact ⟨A * (1+R)^k,by positivity,fun i z => h i z R hR⟩

theorem add (hf : Local S f) (hg : Local S g) : Local S (fun i z => f i z + g i z) := by
  constructor
  · obtain ⟨A,k,ha,h⟩ := hf.envelope
    obtain ⟨B,l,hb,j⟩ := hg.envelope
    refine ⟨A+B,k+l,add_nonneg ha hb,fun i z R hR hz => ?_⟩
    have hr : 1 ≤ 1 + R := le_add_of_nonneg_right hR
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h i z R hR hz).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (Nat.le_add_right _ _)) ha))
      ((j i z R hR hz).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (Nat.le_add_left _ _)) hb)))
  intro R hR
  obtain ⟨A,ha,h⟩ := hf.lipschitz R hR
  obtain ⟨B,hb,k⟩ := hg.lipschitz R hR
  refine ⟨A+B,add_nonneg ha hb,fun i j n z w δ hδ hz hw hc => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i j n z w δ hδ hz hw hc)
    (k i j n z w δ hδ hz hw hc))

theorem sum {T : Type} (s : Finset T) {p : T → Rule d E} (h : ∀ t ∈ s, Local S (p t)) :
    Local S (fun i z => ∑ t ∈ s, p t i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using fixed S d (0:E)
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self _ _)).add
      (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ H]

theorem map (hf : Local S f) (L : E →L[ℝ] F) : Local S (fun i z => L (f i z)) := by
  constructor
  · obtain ⟨A,k,ha,h⟩ := hf.envelope
    refine ⟨‖L‖ * A,k,mul_nonneg (norm_nonneg _) ha,fun i z R hr hz => ?_⟩
    rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h i z R hr hz) (norm_nonneg _))
  intro R hr
  obtain ⟨A,ha,h⟩ := hf.lipschitz R hr
  refine ⟨‖L‖ * A,mul_nonneg (norm_nonneg _) ha,fun i j n z w δ hδ hz hw hc => ?_⟩
  rw [← map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (h i j n z w δ hδ hz hw hc) (norm_nonneg _))

theorem app {L : Rule d (E →L[ℝ] F)} (hL : Local S L) (hf : Local S f) :
    Local S (fun i z => L i z (f i z)) := by
  constructor
  · obtain ⟨A,k,ha,h⟩ := hL.envelope
    obtain ⟨B,l,hb,j⟩ := hf.envelope
    refine ⟨A*B,k+l,mul_nonneg ha hb,fun i z R hR hz => ?_⟩
    rw [pow_add,mul_mul_mul_comm A]
    exact ((L i z).le_opNorm _).trans (mul_le_mul (h i z R hR hz) (j i z R hR hz)
      (norm_nonneg _) (by positivity))
  intro R hR
  obtain ⟨A,ha,h⟩ := hL.lipschitz R hR
  obtain ⟨B,hb,k⟩ := hf.lipschitz R hR
  obtain ⟨U,hu,l⟩ := hL.ball hR.le
  obtain ⟨V,hv,r⟩ := hf.ball hR.le
  refine ⟨U*B + A*V,by positivity,fun i j n z w δ hδ hz hw hc => ?_⟩
  let a := i + S.k*n
  let b := j + S.k*n
  have eq : L a z (f a z) - L b w (f b w) =
      L a z (f a z - f b w) + (L a z - L b w) (f b w) := by
    rw [map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [eq,add_mul,mul_assoc,mul_right_comm A]
  exact (norm_add_le _ _).trans (add_le_add
    (((L a z).le_opNorm _).trans
      (mul_le_mul (l a z hz) (k i j n z w δ hδ hz hw hc) (norm_nonneg _) hu))
    (((L a z - L b w).le_opNorm _).trans (mul_le_mul (h i j n z w δ hδ hz hw hc)
      (r b w hw) (norm_nonneg _) (mul_nonneg ha (add_nonneg hδ (S.nonneg n))))))

theorem bilinear {g : Rule d F} (hf : Local S f) (hg : Local S g)
    (L : E →L[ℝ] F →L[ℝ] H) : Local S (fun i z => L (f i z) (g i z)) :=
  (hf.map L).app hg

end Local
end KS.Block
