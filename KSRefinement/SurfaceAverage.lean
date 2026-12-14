import KSRefinement.BlockConstraint

/-!
# The curl of an averaged block

Two independent cubic translations and two longitudinal indices
describe the averaged fillings of the coarse square. Retaining the
indices separately avoids counting a filling more than once.
-/

noncomputable section
namespace KS.Block
open Fiber Finset
open Cover (Edge Site Field anchor step)

variable {N : ℕ}

def patch (z : Site) (i j : Dir) (u v : Alias N) (k l : Fin N) :=
  (sample (z,j) (u,v,l)).1 + Pi.single i (k.val:ℤ)

theorem patch_swap (z : Site) (i j : Dir) (u v : Alias N) (k l : Fin N) :
    patch z i j u v k l = patch z j i v v l k + (anchor u - anchor v) := by
  simp only [patch,sample,offset]
  abel

theorem patch_comm (z : Site) (i j : Dir) (u v : Alias N) (k l : Fin N) :
    patch z i j u v k l = patch z j i u v l k := by
  simp only [patch,sample,offset]
  abel

def surface (N : ℕ) (z : Site) (i j : Dir) (g : Site → ℝ) :=
  (∑ u : Alias N, ∑ v : Alias N, ∑ l : Fin N, ∑ k : Fin N,
    g (patch z i j u v k l)) / (N:ℝ)^8

theorem surface_comm (N : ℕ) (z : Site) (i j : Dir) (g : Site → ℝ) :
    surface N z i j g = surface N z j i g := by
  unfold surface
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => congrArg g (patch_comm _ _ _ _ _ _ _)

theorem surface_sub (N : ℕ) (z : Site) (i j : Dir) (f g : Site → ℝ) :
    surface N z i j (fun x => f x - g x) = surface N z i j f - surface N z i j g := by
  simp only [surface,sum_sub_distrib,sub_div]

theorem patch_line (z : Site) (i j : Dir) (u v : Alias N) (l : Fin N) (A : Field) :
    ∑ k : Fin N, Slab.derivative N A (patch z i j u v k l,j) i =
      (N:ℝ) * (A (sample (step z i,j) (u,v,l)) - A (sample (z,j) (u,v,l))) := by
  let y := offset j (u,v,l)
  have h := walk_sum N (fun x => A (x,j)) (N • z + y) i
  rw [walk_multiple] at h
  simp only [Slab.derivative,← mul_sum]
  exact congrArg ((N:ℝ) * ·) h

theorem surface_diff (hN : 0 < N) (z : Site) (i j : Dir) (A : Field) :
    surface N z i j (fun x => Slab.derivative N A (x,j) i) =
      block N A (step z i,j) - block N A (z,j) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  simp only [surface,patch_line,← mul_sum,sum_sub_distrib,block,mean,Fintype.sum_prod_type]
  field_simp
  ring

def scaledCurl (N : ℕ) (A : Field) (i j : Dir) (x : Site) :=
  Slab.derivative N A (x,j) i - Slab.derivative N A (x,i) j

theorem surface_curl (hN : 0 < N) (z : Site) (i j : Dir) (A : Field) :
    surface N z i j (scaledCurl N A i j) = Cover.curl (block N A) (z,i,j) := by
  unfold scaledCurl
  rw [surface_sub,surface_diff hN,surface_comm,surface_diff hN]
  unfold Cover.curl
  abel

theorem recover_curl {c : ℝ} (hc : 0 < c) (hN : 0 < N)
    {A : Field} (ha : Slab.boundedField A) (z : Site) (i j : Dir) :
    surface N z i j (scaledCurl N (Slab.extend N c A) i j) = Cover.curl A (z,i,j) := by
  rw [surface_curl hN,block_extend hc hN ha]

end KS.Block
