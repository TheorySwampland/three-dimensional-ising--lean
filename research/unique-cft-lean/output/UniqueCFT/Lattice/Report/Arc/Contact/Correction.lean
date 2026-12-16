module

public import UniqueCFT.Lattice.Report.Arc.Contact.Identity
public import UniqueCFT.Lattice.Report.Arc.Contact.Scale
public import UniqueCFT.Lattice.Report.Arc.Far.Invisible
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Outside the taper plateau only the tail of the inserted local
reading enters the conditional covariance. Inside its support the
conditional product contains the rapidly invisible marked reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling Separation Rigidity.Profile
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    {n : ℕ} (hn : 2 ≤ n) (b : Null.Base B) (w : Weight) (a : Y) (q : B ⊗[ℝ] Space Y)

theorem pair_outer {k : ℕ} {F : Local B Y} (he : Separation.Outside 0 k F)
    (J : Local B Y) : pair (project b w a q k) J F = 0 := by
  have h₀ : project b w a q k F = F := by
    apply eval_ext
    intro x
    rw [project_apply]
    have hh (v) : eval (Instrument.overwrite (box k) x v) F = eval x F := by
      have h := he (Instrument.overwrite (box k) x v) x
        (fun i hi => by simp [Instrument.overwrite,hi])
      simpa only [neg_zero,←shiftA_eval,Arc.shift_zero] using h
    simp only [hh,←Finset.sum_mul,mass_total,one_mul]
  have hp := Far.project_outer b w a q he J
  rw [neg_zero,Arc.shift_zero] at hp
  rw [pair,h₀,prod_comm J,hp,prod_comm,sub_self]

omit [FiniteDimensional ℝ B] [Fintype Y] in
theorem pair_sub (P : Module.End B (Local B Y)) (J V U : Local B Y) :
    pair P J (V-U) = pair P J V - pair P J U := by
  simp only [pair,map_sub]
  abel

def weight (i : Index) := taper hn (i.1+1) 0 i.2

theorem outside_rows (J V : Local B Y) :
    (size n).Rows (fun i => (1-weight hn i) •
      pair (project b w a q (n^i.1)) J (shiftA B Y i.2 V)) := by
  let X := fun i : Index => shiftA B Y i.2 (V - truncate a (radius n i / 4) V)
  have hx : (size n).Rows X :=
    (trim_error a (trim_near n) V).translate (v := Prod.snd) (short_site n)
  have hj := (size n).const_rows J
  have hp := (project_rows b w a q (short_box n) (hx.left hj)).sub
    ((project_rows b w a q (short_box n) hx).left
      (project_rows b w a q (short_coarse (short_box n)) hj))
  have hc : (size n).coarse.Bound (weight hn) :=
    ((size n).constant 1).le fun i => taper_bound hn _ _ _
  have ht : (size n).Rows (fun i => (1-weight hn i) • pair (project b w a q (n^i.1)) J (X i)) := by
    intro l p
    simp only [map_smul,map_smul_eq_mul,Real.norm_eq_abs]
    exact (hp l p).left (((size n).constant 1).sub hc).abs
  refine ht.congr fun i => ?_
  by_cases hw : weight hn i = 1
  · rw [hw,sub_self,zero_smul,zero_smul]
  have hs : n^(i.1+1) < latticeRadius i.2 := by
    by_contra! he
    apply hw
    apply radialCut_cutoff.near (scale_pos hn _)
    rw [add_zero,real_norm]
    exact_mod_cast he
  have hm : n^i.1 + radius n i / 4 < latticeRadius (i.2-0) := by
    rw [sub_zero]
    have ht := Nat.mul_le_mul_left (n^i.1) hn
    rw [pow_succ] at hs
    unfold radius
    omega
  unfold X
  rw [map_sub,pair_sub,pair_outer b w a q ((truncate_reads a _ V).outside _ _ hm),sub_zero]

theorem inside_rows {J : Local B Y} (hJ : J ∈ extended b w a q) (V : Local B Y) :
    (size n).Rows (fun i => weight hn i • prod B Y
      (project b w a q (n^i.1) J) (project b w a q (n^i.1) (shiftA B Y i.2 V))) := by
  have hj : (size n).Rows (fun i => weight hn i • project b w a q (n^i.1) J) := by
    intro l p
    refine ⟨0,fun d => ?_⟩
    obtain ⟨C,hC,he⟩ := Far.finite_extended hJ d p l
    refine ⟨(1+2*(n:ℝ))^d*C,by positivity,fun i => ?_⟩
    dsimp only
    rw [pow_zero,mul_one]
    by_cases hw : weight hn i = 0
    · rw [hw,zero_smul,map_zero,map_zero,abs_zero,mul_zero]
      positivity
    have hs : (latticeRadius i.2:ℝ) ≤ 2*(n:ℝ)^(i.1+1) := by
      by_contra! hh
      exact hw (radialCut_cutoff.far (scale_pos hn _) (by rw [add_zero,real_norm]; exact hh))
    have hr : (size n).gap i ≤ (1+2*(n:ℝ))*(1+((n^i.1:ℕ):ℝ)) := by
      change (size n).extent i ≤ _
      rw [extent,Nat.cast_pow]
      rw [pow_succ] at hs
      linarith only [hs,Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg (apply_nonneg _ _),map_smul,map_smul_eq_mul,Real.norm_eq_abs]
    have hp : |weight hn i| ≤ 1 := taper_bound hn _ _ _
    have hg : 0 ≤ gauge p (coefficient l (project b w a q (n^i.1) J)) := apply_nonneg _ _
    refine (mul_le_mul (pow_le_pow_left₀ ((size n).gap_pos _).le hr d)
      (mul_le_of_le_one_left hg hp) (mul_nonneg (abs_nonneg _) hg) (by positivity)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _) (by positivity)
  have hv := ((size n).const_rows V).translate (v := Prod.snd) (short_coarse (short_site n))
  refine (hj.prod (project_rows b w a q (short_coarse (short_box n)) hv)).congr fun i => ?_
  rw [LinearMap.map_smul_of_tower,LinearMap.smul_apply]

theorem correction_rows {J : Local B Y} (hJ : J ∈ extended b w a q) (V : Local B Y) :
    (size n).Rows (fun i =>
      correction (project b w a q (n^i.1)) J V (taper hn (i.1+1) 0) i.2) :=
  (outside_rows hn b w a q J V).sub (inside_rows hn b w a q hJ V)

end UniqueCFT.Report.Arc.Contact
end
