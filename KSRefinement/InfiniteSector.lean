import KSRefinement.PhysicalSector

/-!
# Infinitely many physical states, even on the one-site torus

A single plaquette trace has infinitely many values. Finite interpolation
in that trace produces arbitrarily many independent gauge-invariant vectors.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy FlowTransfer Module MeasureTheory Real

variable {N : ℕ}

private def plaquette (N : ℕ) : CF N :=
  ⟨fun U => (normalizedTrace (holonomy U (rectangle 0 1 1)) : ℂ),
    cont (rectangle_mem 0).re⟩

private theorem unit_pair (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (⟨√(1-t),0,√t,0⟩ : Quaternion ℝ) ∈ unitary (Quaternion ℝ) := by
  have h : Quaternion.normSq (⟨√(1-t),0,√t,0⟩ : Q) = 1 := by
    rw [Quaternion.normSq_def']
    simp [← sq,Real.sq_sqrt ht,Real.sq_sqrt (sub_nonneg.mpr ht')]
  constructor <;> simp [Quaternion.star_mul_self,Quaternion.self_mul_star,h]

private theorem trace_value (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ U : Config N, plaquette N U = ((1 - 2*t : ℝ) : ℂ) := by
  let i : SU2 := ⟨⟨0,1,0,0⟩,by
    simp [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star,
      Quaternion.normSq_def']⟩
  let j : SU2 := ⟨_,unit_pair t ht ht'⟩
  let U : Config N := fun _ => ![i,j]
  refine ⟨U,Complex.ofReal_injective.eq_iff.mpr ?_⟩
  change normalizedTrace (holonomy U (rectangle 0 1 1)) = _
  have h (x : Vertex N) (k : Fin 2) : side U x k 1 = U x k := by
    simp only [side_succ _ _ _ 0,side_zero,zero_smul,add_zero,one_mul]
  rw [rectangle_sides]
  simp only [closeSides,sides,h]
  change ((i.val * j.val) * star (j.val * i.val)).re = _
  simp [i,j,Quaternion.mul_re,Quaternion.mul_imI,Quaternion.mul_imJ,Quaternion.mul_imK]
  nlinarith [Real.sq_sqrt ht,Real.sq_sqrt (sub_nonneg.mpr ht')]

private theorem sequence (N : ℕ) :
    ∃ U : ℕ → Config N, Function.Injective (fun i => plaquette N (U i)) := by
  let t : ℕ → ℝ := fun i => (1 + (i : ℝ))⁻¹
  have h (i : ℕ) : ∃ U : Config N, plaquette N U = ((1-2*t i : ℝ) : ℂ) :=
    trace_value _ _ (by unfold t; positivity)
      (inv_le_one_of_one_le₀ (by simp))
  choose U hU using h
  refine ⟨U,fun i j hij => ?_⟩
  simp only [hU,Complex.ofReal_inj] at hij
  have ht : t i = t j := by linarith
  simpa [t] using ht

variable [NeZero N]

theorem sector_infinite (N : ℕ) [NeZero N] : ¬FiniteDimensional ℂ (sector N) := by
  intro h
  let m := finrank ℂ (sector N) + 1
  obtain ⟨U,hU⟩ := sequence N
  let f : Fin m → CF N := fun i =>
    ⟨fun V => ∏ j ∈ Finset.univ.erase i, (plaquette N V - plaquette N (U j)),
      continuous_finset_prod _ fun j _ => (plaquette N).continuous.sub continuous_const⟩
  have hmem (i : Fin m) : liftC N (f i) ∈ sector N := by
    refine (physical _).mpr ⟨f i,lift_ae _,fun g => ae_of_all _ fun V => ?_⟩
    simp only [f,plaquette,ContinuousMap.coe_mk,holonomy_gauge,normalizedTrace_conj]
  let v : Fin m → sector N := fun i => ⟨_,hmem i⟩
  have hi : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he : ∑ j, c j • f j = 0 := by
      apply lift_inj N
      rw [map_sum,map_zero]
      simp only [map_smul]
      have hh := congrArg Subtype.val hc
      rw [Submodule.coe_sum] at hh
      exact hh
    have h0 := DFunLike.congr_fun he (U i)
    rw [ContinuousMap.sum_apply,Finset.sum_eq_single i] at h0
    · change c i * f i (U i) = 0 at h0
      apply (mul_eq_zero.mp h0).resolve_right
      simp only [f,ContinuousMap.coe_mk]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr fun h' =>
        (Finset.mem_erase.mp hj).1 (Fin.ext (hU h').symm)
    · intro j _ hji
      have hj : f j (U i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ i⟩) (sub_self _)
      rw [ContinuousMap.smul_apply,hj,smul_zero]
    · simp
  have hm := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hm
  exact Nat.not_succ_le_self _ hm

theorem full_infinite (N : ℕ) [NeZero N] : ¬FiniteDimensional ℂ (SpatialL2 N) := by
  intro h
  exact sector_infinite N (inferInstanceAs (FiniteDimensional ℂ (sector N)))

variable {G : ℝ}

theorem physical_basis (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    ∃ (b : HilbertBasis ℕ ℂ (sector N)) (e : ℕ → ℝ),
      ∀ i, (model N hG a).State (e i) (b i).val := by
  letI := separable N
  letI := UniformSpace.secondCountable_of_separable (SpatialL2 N)
  letI : SecondCountableTopology (sector N) :=
    inferInstanceAs (SecondCountableTopology ↥(sector N : Set (SpatialL2 N)))
  exact (model N hG a).sector_basis (sector N) (sector_infinite N) (stable_sector hG a)

theorem full_basis (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    Nonempty (model N hG a).Basis := by
  letI := separable N
  exact (model N hG a).exists_basis (full_infinite N)

end KS.Hamiltonian.Poly
