import KSRefinement.SurfaceInequality
import KSRefinement.SlabFinite
import KSRefinement.GridEnergy

/-!
# Only a fixed set of coarse cells meets a filling

Freeze one cubic translation and both longitudinal indices. Moving
the other translation now samples each microscopic site at most once.
Allow an extra microscopic step for the spatial plaquette estimate.
-/

noncomputable section
namespace KS.Block
open Finset Fiber
open Cover (Site anchor cell size)
open SlabTime (site)

variable {N : ℕ} {d : Site}

@[irreducible] def near : Finset Site := univ.image (Grid.displacement (r := 4))

theorem near_iff {x : Site} : x ∈ near ↔ size x ≤ 4 := by
  rw [near]
  constructor
  · intro hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact Grid.displacement_le _
  intro hx
  obtain ⟨u,rfl⟩ := Grid.in_box hx
  exact mem_image_of_mem _ (mem_univ u)

theorem cell_near (hN : 0 < N) (x : Site) (hd : size d ≤ 4*N) :
    cell N (x+d) - cell N x ∈ near := by
  apply near_iff.mpr
  apply Finset.sup_le_iff.mpr
  intro i _
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  have hh := (Cover.coord_le d i).trans hd
  have hu := Int.ediv_le_ediv hn (show x i + d i ≤ x i + (4:ℤ) * N by omega)
  have hl := Int.ediv_le_ediv hn (show x i + (-4:ℤ) * N ≤ x i + d i by omega)
  rw [Int.add_mul_ediv_right _ _ hn.ne'] at hu hl
  simp only [Pi.sub_apply,cell,Pi.add_apply]
  omega

theorem patch_shift (z : Site) (i j : Dir) (v : Alias N) (k l : Fin N)
    (hd : size d ≤ 1) :
    ∃ t : Site, size t ≤ 4*N ∧ ∀ u, patch z i j u v k l + d = site z u + t := by
  have h (i : Dir) (m : Fin N) : size (Pi.single i (m.val:ℤ)) ≤ N := by
    apply Finset.sup_le_iff.mpr
    intro j _
    rw [Pi.single_apply]
    split <;> simp [m.isLt.le]
  have hv : size (-anchor v) ≤ N := by
    rw [Cover.size_neg]
    exact Finset.sup_le_iff.mpr fun i _ => by simp [anchor,(v i).isLt.le]
  refine ⟨-anchor v + Pi.single j (l.val:ℤ) + Pi.single i (k.val:ℤ) + d,?_,fun u => ?_⟩
  · refine (Cover.size_add _ _).trans ((Nat.add_le_add
      ((Cover.size_add _ _).trans (Nat.add_le_add
      ((Cover.size_add _ _).trans (Nat.add_le_add hv (h j l))) (h i k))) hd).trans ?_)
    have := k.isLt
    omega
  simp only [patch,sample,offset,site]
  abel

def neighborhood (z : Site) (N : ℕ) (f : Site → ℝ) :=
  ∑ y ∈ near, SlabTime.cube N (fun u => f (site (z+y) u))

theorem translate_sum_le (S : Finset Site) (hN : 0 < N) (z : Site) (hd : ∀ x, cell N (x+d) - cell N x ∈ S)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ u : Alias N, f (site z u + d)) ≤ (∑ y ∈ S, SlabTime.cube N (fun u => f (site (z+y) u))) * (N:ℝ)^3 := by
  let L := fun u : Alias N => site z u + d
  let R := fun p : Site × Alias N => site (z+p.1) p.2
  let D := S ×ˢ (univ : Finset (Alias N))
  have hL : Function.Injective L := fun a b he => by
    have hh : site z a = site z b := add_right_cancel he
    exact congrArg Prod.snd ((SlabTime.site_bijective hN).1 (a₁ := (z,a)) (a₂ := (z,b)) hh)
  have hR : Function.Injective R := by
    rintro ⟨a,b⟩ ⟨e,g⟩ he
    have hh : (z+a,b) = (z+e,g) := (SlabTime.site_bijective hN).1 he
    exact Prod.ext (add_left_cancel (Prod.mk.inj hh).1) (Prod.mk.inj hh).2
  have hs : univ.image L ⊆ D.image R := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨a,b⟩,ha⟩ := (SlabTime.site_bijective hN).2 (L u)
    change site a b = site z u + d at ha
    have hy := hd (site z u)
    rw [← ha,SlabTime.cell_site hN,SlabTime.cell_site hN] at hy
    refine mem_image.mpr ⟨(a-z,b),mem_product.mpr ⟨hy,mem_univ _⟩,?_⟩
    change site (z+(a-z)) b = site z u + d
    rw [show z+(a-z) = a by abel,ha]
  have hh := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => hf _)
  rw [sum_image hL.injOn,sum_image hR.injOn] at hh
  refine hh.trans_eq ?_
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  simp only [D,sum_product,R,SlabTime.cube,sum_mul,div_mul_cancel₀ _ (by positivity :
    (N:ℝ)^3 ≠ 0)]

theorem surface_box (hN : 0 < N) (z : Site) (i j : Dir) (hd : size d ≤ 1)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    surface N z i j (fun x => f (x+d)) ≤ neighborhood z N f := by
  apply surface_le hN
  intro v l k
  obtain ⟨t,ht,h⟩ := patch_shift z i j v k l hd
  simp only [h]
  exact translate_sum_le near hN z (fun x => cell_near hN x ht) hf

end KS.Block
