import KSRefinement.ChangeWeight

/-!
# Uniqueness using only local axial fields

Polarization is carried out on the subspace of finite support fields
vanishing on the axial tree. Its point probes detect every coefficient
except the tree entries, which vanish by the normalization.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted Envelope Decay Finset Real Filter
open scoped Classical
variable {n : ℕ} {μ : ℝ} {a : KernelCost} {F G : Form LogField n}

variable {ν : ℝ} {v w : Coeff Component n}

def localFields : Submodule ℝ LogField where
  carrier := {x | LocalField x}
  zero_mem' := ⟨fun _ _ => rfl,0,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,r,hr⟩ ⟨hy,s,hs⟩
    refine ⟨fun e he => ?_,max r s,fun e he => ?_⟩
    · change x e + y e = 0
      rw [hx e he,hy e he,add_zero]
    change x e + y e = 0
    rw [hr e ((le_max_left ..).trans_lt he),hs e ((le_max_right ..).trans_lt he),add_zero]
  smul_mem' := by
    rintro c x ⟨hx,r,hr⟩
    refine ⟨fun e he => ?_,r,fun e he => ?_⟩
    · change c * x e = 0
      rw [hx e he,mul_zero]
    change c * x e = 0
    rw [hr e he,mul_zero]

theorem local_basis {e : Component} (he : ¬onTree e.1) : LocalField (basisField e) := by
  refine ⟨fun i hi => ?_,Cover.radius e,fun i hi => ?_⟩
  · exact lp.single_apply_ne _ _ _ (show i ≠ e from fun h => he (h ▸ hi))
  exact lp.single_apply_ne _ _ _ (show i ≠ e from fun h => (lt_irrefl _ (h ▸ hi)))

def localForm (F : Form LogField n) : Form localFields n :=
  F.compContinuousLinearMap (fun _ => localFields.subtypeL)

theorem localForm_symm (h : F.Symm) : (localForm F).Symm :=
  fun σ v => h σ (fun i => (v i).val)

theorem local_polarization (hf : F.Symm) (hg : G.Symm)
    (he : ∀ x, LocalField x → F (fun _ => x) = G (fun _ => x))
    (x : Fin n → LogField) (hx : ∀ i, LocalField (x i)) : F x = G x := by
  have h : localForm F = localForm G :=
    (localForm_symm hf).ext (localForm_symm hg) (fun v => he _ v.property)
  exact congrArg (fun M : Form localFields n => M (fun i => ⟨x i,hx i⟩)) h

namespace Canonical

theorem same (hv : Canonical v) (hw : Canonical w) (hp : 0 < μ) (hq : 0 < ν)
    (he : ∀ x : LogField, LocalField x →
      form hp 0 Cover.radius n v (fun _ => x) = form hq 0 Cover.radius n w (fun _ => x)) :
    SameTensor Cover.radius μ ν v w := by
  intro z
  by_cases h : ∃ i, onTree (z i).1
  · obtain ⟨i,hi⟩ := h
    rw [hv.2 z i hi,hw.2 z i hi,zero_mul,zero_mul]
  rw [← probe hp,← probe hq]
  exact local_polarization (hv.1.form_symm hp _ _) (hw.1.form_symm hq _ _) he _
    (fun i => local_basis (fun hi => h ⟨i,hi⟩))

theorem ext (hv : Canonical v) (hw : Canonical w) (hp : 0 < μ)
    (he : ∀ x : LogField, LocalField x →
      form hp 0 Cover.radius n v (fun _ => x) = form hp 0 Cover.radius n w (fun _ => x)) :
    v = w := (hv.same hw hp hp he).eq

theorem reweight (hv : Canonical v) (h : ν ≤ μ) :
    Canonical (Rooted.reweight Cover.radius h n v) := by
  constructor
  · intro σ z
    rw [reweight_apply,reweight_apply,hv.1 σ,radius_perm]
  intro z i hi
  rw [reweight_apply,hv.2 z i hi,zero_mul]

theorem zero : Canonical (0 : Coeff Component n) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem sub (hv : Canonical v) (hw : Canonical w) : Canonical (v-w) := by
  refine ⟨hv.1.sub hw.1,fun z i hi => ?_⟩
  change v z - w z = 0
  rw [hv.2 z i hi,hw.2 z i hi,sub_zero]

theorem add (hv : Canonical v) (hw : Canonical w) : Canonical (v+w) := by
  refine ⟨fun σ z => congrArg₂ (· + ·) (hv.1 σ z) (hw.1 σ z),fun z i hi => ?_⟩
  change v z + w z = 0
  rw [hv.2 z i hi,hw.2 z i hi,add_zero]

theorem smul (hv : Canonical v) (c : ℝ) : Canonical (c • v) := by
  refine ⟨fun σ z => congrArg (c * ·) (hv.1 σ z),fun z i hi => ?_⟩
  change c * v z = 0
  rw [hv.2 z i hi,mul_zero]

theorem sum {ι : Type} (s : Finset ι) {V : ι → Coeff Component n}
    (h : ∀ i ∈ s, Canonical (V i)) : Canonical (∑ i ∈ s, V i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Canonical
end KS.Axial

namespace KS.Tile.ShellChart
open Axial Cover Trial Block Rooted Iteration Envelope Decay Smooth Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ} {s μ : ℝ}
  {Q : ShellChart A k} {Y : Q.Assignment} {a : KernelCost} {u : ℕ → ℝ} {v : Jets}


theorem Assignment.Represents.unique {ν : ℝ} {hμ : 0 < μ} {hν : 0 < ν} {w : Jets}
    (hv : Y.Represents hμ m v) (hw : Y.Represents hν m w)
    (d : Degree 5) (cv : Canonical (v d)) (cw : Canonical (w d)) :
    SameTensor Cover.radius μ ν (v d) (w d) :=
  cv.same cw hμ hν fun x hx => (hv d x hx).symm.trans (hw d x hx)

end KS.Tile.ShellChart
