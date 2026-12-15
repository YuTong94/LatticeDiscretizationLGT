import KSRefinement.WeightDiagonal

/-!
# Realizing a family of jets at all dyadic ratios

An orbit can be specified by the arrays themselves, their Gaussian
entry, uniform bounds, and a two-cutoff estimate. The source used for
realization is the prescribed next value minus the transported current
one, constant as a function of the earlier entries. The converse uses
the verified triangular comparison theorem.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {A : Interaction S} {X Y : ℕ → Jets} {ν : ℝ}

structure RatioBound (S : Schedule) {E : Type} [NormedAddCommGroup E] (f : ℕ → E) : Prop where
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖f i‖ ≤ B
  compared : ∃ B : ℝ, 0 ≤ B ∧ ∀ i j n,
    ‖f (i+S.k*n) - f (j+S.k*n)‖ ≤ B * (rate S.s)^n

namespace RatioBound
variable {E : Type} [NormedAddCommGroup E] {f : ℕ → E}

theorem shift (h : RatioBound S f) (p : ℕ) : RatioBound S (fun i => f (i+p)) := by
  obtain ⟨⟨B,hb,hB⟩,⟨C,hc,hC⟩⟩ := h
  refine ⟨⟨B,hb,fun i => hB _⟩,⟨C,hc,fun i j n => ?_⟩⟩
  simpa only [add_right_comm i p,add_right_comm j p] using hC (i+p) (j+p) n

theorem rule (h : RatioBound S f) (d : Degree 5) : Local S (d := d) (fun i _ => f i) := by
  obtain ⟨C,hc,hC⟩ := h.compared
  exact Local.sequence S d f h.bounded ⟨C,hc,fun j n => by simpa using hC 0 j n⟩

theorem reweight {n : ℕ} {v : ℕ → Coeff Component n} (h : RatioBound S v)
    (hp : 0 < ν) (hl : ν ≤ S.μ) :
    RatioBound (S.withWeight hp hl) (fun i => Rooted.reweight Cover.radius hl n (v i)) := by
  obtain ⟨⟨B,hb,hB⟩,⟨C,hc,hC⟩⟩ := h
  refine ⟨⟨B,hb,fun i => (reweight_norm ..).trans (hB i)⟩,⟨C,hc,fun i j n => ?_⟩⟩
  rw [← map_sub]
  exact (reweight_norm ..).trans (hC i j n)

end RatioBound

structure Orbit (S : Schedule) (X : ℕ → Jets) : Prop where
  gaussian : ∀ i, X i principal = S.quadratic i
  control : ∀ d, RatioBound S (fun i => X i d)

theorem Interaction.orbit (h : A.Regular) : Orbit S A.atRatio := by
  obtain ⟨B,hb,hB⟩ := A.initial h
  obtain ⟨C,hc,hC⟩ := A.comparison h
  refine ⟨principal_value A,fun d => ⟨⟨B,hb.le,fun i => hB i d⟩,C+C,by positivity,?_⟩⟩
  intro i j n
  have he (p : ℕ) :
      ‖A.atRatio (S.k*n) d - A.atRatio (p+S.k*n) d‖ ≤ C * (rate S.s)^n := by
    have h' := hC d (0,p) n
    rw [A.unique_path,A.unique_path] at h'
    simpa only [Schedule.stage,logRatio,Bool.false_eq_true,if_false,if_true,zero_add,
      Nat.sub_zero] using h'
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.atRatio (S.k*n) d) _).trans ?_
  rw [norm_sub_rev _ (A.atRatio (S.k*n) d)]
  exact add_le_add (he i) (he j)

def realization (S : Schedule) (X : ℕ → Jets) : Interaction S where
  seed i := X i
  source d i _ := X (i+S.k) d - S.transport d i (X i d)

theorem Orbit.regular (h : Orbit S X) : (realization S X).Regular := by
  intro d _
  have hi := ((h.control d).shift S.k).rule d
  have ht := (S.transport_rule d d).app ((h.control d).rule d)
  simpa only [realization,sub_eq_add_neg,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply] using hi.add (ht.map (-ContinuousLinearMap.id ℝ _))

theorem Interaction.first_step (A : Interaction S) {r : ℕ} (hr : r < S.k)
    (d : Degree 5) (hd : ¬d.Gaussian) : A.atRatio r d = A.seed ⟨r,hr⟩ d := by
  change A.first.x d _ _ = _
  rw [show S.depth r = 0 from Nat.div_eq_of_lt hr,A.first.start_eq d hd]
  change A.seed (S.remainder (logRatio (finer _))) d = _
  rw [logRatio_finer,show (S.remainder r).val = r from Nat.mod_eq_of_lt hr]
  exact congrArg (fun j => A.seed j d) (Fin.ext (Nat.mod_eq_of_lt hr))

theorem Interaction.next_step (A : Interaction S) (r : ℕ) (d : Degree 5)
    (hd : ¬d.Gaussian) :
    A.atRatio (r+S.k) d = S.transport d r (A.atRatio r d) +
      A.source d r (fun e => A.atRatio r e.val) := by
  have hh (n : ℕ) (e : Degree 5) :
      A.common.x e (finer r) n = A.atRatio (r+S.k*n) e := by
    rw [A.unique_path,Schedule.stage,logRatio_finer]
  have h := A.common.step d hd (finer r) 0
  have hz (e : Degree 5) : A.common.x e (finer r) 0 = A.atRatio r e := by
    simpa using hh 0 e
  have he : A.common.x d (finer r) (0+1) = A.atRatio (r+S.k) d := by simpa using hh 1 d
  rw [he,hz,show (fun e : {e : Degree 5 // e.Earlier d} => A.common.x e.val (finer r) 0) =
    (fun e : {e : Degree 5 // e.Earlier d} => A.atRatio r e.val) from funext fun e => hz e.val] at h
  have hs : S.stage (finer r) 0 = r := by simp [Schedule.stage]
  change _ = _ + A.source d (S.stage (finer r) 0) _ at h
  rw [hs] at h
  exact h

theorem Orbit.realizes (h : Orbit S X) : (realization S X).atRatio = X := by
  funext r d
  by_cases hd : d.Gaussian
  · rw [principal_of_gaussian d hd,principal_value,h.gaussian]
    rfl
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < S.k
    · rw [Interaction.first_step _ hr d hd]
      rfl
    let j := r - S.k
    have he : j + S.k = r := Nat.sub_add_cancel (not_lt.mp hr)
    have hj : j < r := by have := S.steps; omega
    have hx := (realization S X).next_step j d hd
    rw [ih j hj] at hx
    rw [← he]
    exact hx.trans (add_sub_cancel _ _)

theorem orbit_iff :
    Orbit S X ↔ ∃ A : Interaction S, A.Regular ∧ A.atRatio = X := by
  refine ⟨fun h => ⟨_,h.regular,h.realizes⟩,?_⟩
  rintro ⟨A,h,rfl⟩
  exact Interaction.orbit h

end KS.Block
