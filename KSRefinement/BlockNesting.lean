import KSRefinement.SlabHierarchy

/-!
# Decomposing the microscopic offsets through an intermediate grid

The averaged derivative has eight independent offsets, including the
last offset from telescoping in the differentiation direction.
-/

noncomputable section
namespace KS.Block
open Fiber Grouping Finset Real
open Cover (Site Edge anchor size)

variable {M P : ℕ}

abbrev Path (M : ℕ) := Sample M × Fin M

def samplesEquiv (M P : ℕ) : Sample M × Sample P ≃ Sample (M*P) :=
  let cube := (Equiv.prodComm (Alias M) (Alias P)).trans (splitEquiv M P)
  let tail := (Equiv.prodProdProdComm (Alias M) (Fin M) (Alias P) (Fin P)).trans
    (cube.prodCongr finProdFinEquiv)
  (Equiv.prodProdProdComm _ _ _ _).trans (cube.prodCongr tail)

def pathsEquiv (M P : ℕ) : Path M × Path P ≃ Path (M*P) :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((samplesEquiv M P).prodCongr finProdFinEquiv)

theorem anchor_join (u : Alias M) (v : Alias P) :
    anchor (join v u) = P • anchor u + anchor v := by
  funext i
  simp only [anchor,join_val,Pi.add_apply,Pi.smul_apply,Nat.cast_add,Nat.cast_mul]
  rw [nsmul_eq_mul]
  ring

theorem single_join (i : Dir) (k : Fin M) (l : Fin P) :
    (Pi.single i ((finProdFinEquiv (k,l)).val:ℤ) : Site) =
      P • Pi.single i (k.val:ℤ) + Pi.single i (l.val:ℤ) := by
  funext j
  simp only [finProdFinEquiv_apply_val,Pi.single_apply,Pi.add_apply,Pi.smul_apply,
    Nat.cast_add,Nat.cast_mul]
  rw [nsmul_eq_mul]
  split <;> ring

theorem offset_join (i : Dir) (s : Sample M) (t : Sample P) :
    offset i (samplesEquiv M P (s,t)) = P • offset i s + offset i t := by
  change anchor (join t.1 s.1) + (-anchor (join t.2.1 s.2.1)) +
    Pi.single i ((finProdFinEquiv (s.2.2,t.2.2)).val:ℤ) = _
  rw [anchor_join,anchor_join,single_join,offset,offset,smul_add,smul_add,smul_neg]
  abel

theorem sample_join (a : Edge) (s : Sample M) (t : Sample P) :
    sample a (samplesEquiv M P (s,t)) = sample (sample a s) t := by
  simp only [sample,offset_join,smul_add,← mul_smul]
  rw [Nat.mul_comm M P,add_assoc]

def position (a : Edge) (j : Dir) (u : Path M) := along a j u.1 u.2

theorem position_join (a : Edge) (j : Dir) (s : Path M) (t : Path P) :
    position a j (pathsEquiv M P (s,t)) = position (position a j s) j t := by
  change (walk (sample a (samplesEquiv M P (s.1,t.1))).1 j (finProdFinEquiv (s.2,t.2)).val,
    a.2) = _
  rw [sample_join]
  simp only [position,along,walk,sample,single_join,smul_add]
  congr 1
  abel

def pathAvg (M : ℕ) (f : Path M → ℝ) := (∑ s, f s) / (M:ℝ)^8

theorem pathAvg_eq (f : Path M → ℝ) :
    pathAvg M f = pathMean M (fun s k => f (s,k)) := by
  rw [pathAvg,Fintype.sum_prod_type,pathMean,mean,← sum_div,div_div]
  ring

theorem pathAvg_sub (f g : Path M → ℝ) :
    pathAvg M f - pathAvg M g = pathAvg M (fun s => f s - g s) := by
  simp only [pathAvg,sum_sub_distrib,sub_div]

theorem pathAvg_bound (hM : 0 < M) {f : Path M → ℝ} {A : ℝ}
    (h : ∀ s, |f s| ≤ A) : |pathAvg M f| ≤ A := by
  rw [pathAvg_eq]
  exact pathMean_bound hM fun s k => h (s,k)

theorem pathAvg_const (hM : 0 < M) (a : ℝ) :
    pathAvg M (fun _ => a) = a := by
  have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [pathAvg,sum_const,card_univ,Fintype.card_prod,sample_card,Fintype.card_fin,← pow_succ,
    nsmul_eq_mul,Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hm)]

theorem pathAvg_split (f : Path (M*P) → ℝ) :
    pathAvg (M*P) f = pathAvg M (fun s => pathAvg P (fun t => f (pathsEquiv M P (s,t)))) := by
  unfold pathAvg
  rw [← Equiv.sum_comp (pathsEquiv M P),Fintype.sum_prod_type,← sum_div,div_div,
    Nat.cast_mul]
  ring

end KS.Block
