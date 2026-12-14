import KSRefinement.InducedLift

/-!
# Exact composition on the universal cover (G4)

At a fixed coarse frequency the intermediate result is a finite
superposition of waves. Apply the first lift to each wave, then
extract the coefficient of an arbitrary point source. The absolute
row of the first lift dominates the intermediate sum.
-/

noncomputable section
namespace KS.Block
open Fiber Strip Real Finset
open Cover (Site Edge)

variable {M N P K : ℕ} {c : ℝ}

theorem nested_wave (hc : 0 < c) (hP : 0 < P) (hK : 0 < K) (a : Edge)
    (v : Vector) (θ : Momentum) :
    HasSum (fun e => (Slab.physical P c a e:ℂ) * symbol P K c e v (center θ))
      (reconstruct (P*K) c a.1 a.2 v (center θ)) := by
  obtain ⟨η,k,hη,hk⟩ := real_box θ
  simp only [hk,symbol_periodic hP hK,reconstruct_periodic (mul_pos hP hK)]
  rw [Grouping.reconstruct hc hP hK hη]
  let v' := Grouping.field η (Slab.lift hc (mul_pos hP hK) hη v)
  have hh := hasSum_sum (s := univ) (fun m _ =>
    Slab.plane_action hc hP a (Grouping.middle η m) (v' m))
  refine hh.congr_fun fun e => ?_
  rw [symbol_group hc hP hK hη,mul_sum]
  rfl

theorem nested_coefficient (hc : 0 < c) (hP : 0 < P) (hK : 0 < K) (a b : Edge) :
    HasSum (fun e => Slab.physical P c a e * induced P K c e b)
      (Slab.physical (P*K) c a b) := by
  let f (e : Edge) (θ : Momentum) := (Slab.physical P c a e:ℂ) *
    (character (center θ) (-b.1) * symbol P K c e (axis b.2) (center θ))
  let g (θ : Momentum) := character (center θ) (-b.1) *
    reconstruct (P*K) c a.1 a.2 (axis b.2) (center θ)
  have hs (θ : Momentum) : HasSum (fun e => f e θ) (g θ) := by
    refine ((nested_wave hc hP hK a (axis b.2) θ).mul_left (character (center θ) (-b.1))).congr_fun ?_
    intro e
    exact mul_left_comm _ _ _
  have hf (e : Edge) : Continuous (f e) := continuous_const.mul
    ((Brillouin.char_continuous _).mul (symbol_continuous hc hP hK _ _))
  have hb (e : Edge) (θ : Momentum) : ‖f e θ‖ ≤ ‖Slab.physical P c a e‖ * Slab.kernelCost c := by
    unfold f
    rw [norm_mul,Complex.norm_real,norm_mul,character_norm,one_mul]
    exact mul_le_mul_of_nonneg_left (symbol_bound hc hP hK _ _ _) (norm_nonneg _)
  have hh := Brillouin.avg_hasSum ((Slab.physical_row hc hP a).norm.mul_right _) hf hb hs
  apply Complex.hasSum_ofReal.mp
  rw [show (Slab.physical (P*K) c a b:ℂ) = Brillouin.avg g from
    Slab.physical_eq (mul_pos hP hK) c a.1 a.2 b]
  refine hh.congr_fun fun e => ?_
  rw [Complex.ofReal_mul,← coefficient hc hP hK]
  exact (Brillouin.avg_const_mul _ _).symm

theorem physical_composition (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    (a b : Edge) :
    HasSum (fun e => induced M N c a e * induced (M*N) K c e b) (induced M (N*K) c a b) := by
  have hh := block_hasSum M a (f := fun x e =>
    Slab.physical (M*N) c x e * induced (M*N) K c e b)
    (g := fun x => Slab.physical (M*N*K) c x b)
    (fun x => nested_coefficient hc (mul_pos hM hN) hK x b)
  simp only [block_mul,Nat.mul_assoc] at hh
  exact hh

theorem G4 (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (hK : 0 < K) (a b : Edge) :
    HasSum (fun e => angles M N c a e * angles (M*N) K c e b) (angles M (N*K) c a b) := by
  simpa only [angles,div_mul_div_comm,Nat.cast_mul] using
    (physical_composition hc hM hN hK a b).div_const ((N:ℝ)*K)

end KS.Block
