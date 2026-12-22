import KSRefinement.LatticeOperator

/-!
# The gauge-invariant sector

Each left and right group translation acts isometrically on the Haar space.
The gauge action restricts to the polynomial domain. Its fixed space is
closed, and the compact inverse restricts to this space.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Set
open scoped InnerProductSpace LinearPMap

variable {N : ℕ} [NeZero N]

theorem preserve (L R : Config N) :
    MeasurePreserving (rotate L R) (spatialHaar N) (spatialHaar N) :=
  (measurePreserving_mul_right (spatialHaar N) R).comp
    (measurePreserving_mul_left (spatialHaar N) L)

def pull (L R : Config N) : SpatialL2 N →ₗᵢ[ℂ] SpatialL2 N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (preserve L R)

theorem pull_ae (L R : Config N) (x : SpatialL2 N) :
    ∀ᵐ U ∂spatialHaar N, pull L R x U = x (rotate L R U) :=
  Lp.coeFn_compMeasurePreserving x (preserve L R)

theorem ae_rep (p : core N) : ∀ᵐ U ∂spatialHaar N, p.val U = rep p U := by
  have h := lift_ae (rep p)
  rwa [lift_rep] at h

theorem pull_rep (L R : Config N) {p q : core N}
    (h : (rep q : Wave N) = rep p ∘ rotate L R) : pull L R p.val = q.val := by
  apply Lp.ext
  filter_upwards [pull_ae L R p.val,ae_rep q,
    (preserve L R).quasiMeasurePreserving.ae (ae_rep p)] with U hp hq hg
  exact hp.trans (hg.trans ((congrFun h U).symm.trans hq.symm))

def left (g : Gauge N) : Config N := fun x _ => g x
def right (g : Gauge N) : Config N := fun x i => (g (x + axis i))⁻¹

def action (g : Gauge N) : SpatialL2 N →L[ℂ] SpatialL2 N :=
  (pull (left g) (right g)).toContinuousLinearMap

theorem action_ae (g : Gauge N) (x : SpatialL2 N) :
    ∀ᵐ U ∂spatialHaar N, action g x U = x (gauge g U) := pull_ae _ _ _

theorem gauge_preserve (g : Gauge N) :
    MeasurePreserving (gauge g) (spatialHaar N) (spatialHaar N) :=
  preserve (left g) (right g)

def sector (N : ℕ) [NeZero N] : Submodule ℂ (SpatialL2 N) :=
  ⨅ g : Gauge N, LinearMap.ker (action g - ContinuousLinearMap.id ℂ (SpatialL2 N)).toLinearMap

theorem mem_sector {x : SpatialL2 N} : x ∈ sector N ↔ ∀ g, action g x = x := by
  simp [sector,Submodule.mem_iInf,sub_eq_zero]

theorem closed_sector (N : ℕ) [NeZero N] : IsClosed (sector N : Set (SpatialL2 N)) := by
  have h : (sector N : Set (SpatialL2 N)) = ⋂ g, {x | action g x = x} := by
    ext
    simp only [SetLike.mem_coe,mem_sector,mem_iInter,mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun g => isClosed_eq (action g).continuous continuous_id

instance complete_sector (N : ℕ) [NeZero N] : CompleteSpace (sector N) :=
  (closed_sector N).completeSpace_coe

theorem physical (x : SpatialL2 N) : x ∈ sector N ↔
    ∃ f : Wave N, (∀ᵐ U ∂spatialHaar N, x U = f U) ∧
      ∀ g, ∀ᵐ U ∂spatialHaar N, f (gauge g U) = f U := by
  rw [mem_sector]
  constructor
  · intro h
    refine ⟨x,ae_of_all _ fun _ => rfl,fun g => ?_⟩
    have he := action_ae g x
    rw [h] at he
    exact he.mono fun _ h' => h'.symm
  rintro ⟨f,hf,hg⟩ g
  apply Lp.ext
  filter_upwards [action_ae g x,hf,hg g,
    (gauge_preserve g).quasiMeasurePreserving.ae hf] with U ha hv h hp
  exact ha.trans (hp.trans (h.trans hv.symm))

variable {G : ℝ}

theorem action_V (g : Gauge N) (G a : ℝ) (x : SpatialL2 N) :
    action g (V N G a x) = V N G a (action g x) := by
  let v : C(Config N, ℝ) := ⟨potential G a,potential_cont G a⟩
  apply Lp.ext
  filter_upwards [action_ae g (V N G a x),Multiplier.apply v (action g x),
    action_ae g x,(gauge_preserve g).quasiMeasurePreserving.ae
      (Multiplier.apply v x)] with U h hv hx hp
  refine h.trans (hp.trans (Eq.trans ?_ hv.symm))
  change (potential G a (gauge g U) : ℂ) * x (gauge g U) =
    (potential G a U : ℂ) * action g x U
  rw [hx,potential,energy_gauge]
  rfl

theorem commute_action (g : Gauge N) (hG : 0 < G) (a : ℝ) (x : SpatialL2 N) :
    (model N hG a).R (action g x) = action g ((model N hG a).R x) := by
  apply Graded.commute
  intro p
  obtain ⟨d,hd⟩ := rep_mem p
  let q := make (rotate_mem hd (left g) (right g))
  have hq : (rep q : Wave N) = rep p ∘ rotate (left g) (right g) := rep_make _
  have hx : action g p.val = q.val := pull_rep _ _ hq
  have hk : action g (K G p).val = (K G q).val := by
    apply pull_rep
    refine (K_rep G q).trans ((congrArg (electric G) hq).trans ?_)
    exact (electric_rotate hd (left g) (right g) G).trans
      (congrArg (fun f : Wave N => f ∘ rotate (left g) (right g)) (K_rep G p).symm)
  refine ⟨q,hx,?_⟩
  change action g (p.val + (K G p).val + V N G a p.val) =
    q.val + (K G q).val + V N G a q.val
  rw [map_add,map_add,hk,action_V,hx]

theorem stable_sector (hG : 0 < G) (a : ℝ) (x : SpatialL2 N) (hx : x ∈ sector N) :
    (model N hG a).R x ∈ sector N := by
  apply mem_sector.mpr
  intro g
  rw [← commute_action,mem_sector.mp hx g]

def physicalR (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) : sector N →L[ℂ] sector N :=
  CompactSpectrum.restrict (model N hG a).R (stable_sector hG a)

theorem physicalR_inj (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    Function.Injective (physicalR N hG a) := by
  intro x y h
  exact Subtype.ext ((model N hG a).R_injective (congrArg Subtype.val h))

theorem physicalR_compact (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    IsCompactOperator (physicalR N hG a) :=
  CompactSpectrum.compact_restrict (model N hG a).R_compact (closed_sector N)
    (stable_sector hG a)

def physicalOp (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) : sector N →ₗ.[ℂ] sector N :=
  Realization.op (physicalR_inj N hG a)

theorem physical_selfadjoint (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) :
    (physicalOp N hG a)† = physicalOp N hG a :=
  Realization.selfadjoint (physicalR_inj N hG a)
    ((model N hG a).R_symmetric.restrict_invariant (stable_sector hG a))

end KS.Hamiltonian.Poly
