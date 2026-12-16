module

public import UniqueCFT.Conformal.Pressure.Budget.LocalTest
public import UniqueCFT.Conformal.Pressure.Budget.LocalRoom
import Mathlib.Tactic.Linarith

/-! Local charges with an enlarged testing system. The testing region
is independent of the compact truncation of the background, including
when its normal coordinate approaches zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s x : ℝ} {i : Rails a L}

def RemoteUpper (G : Ground H) : Prop :=
  ∀ {w : ℝ} {g f : Profile}, Remote w g → Small w f →
    Nonempty (UpperRectangle G.vacuum
      (oppositeCut G.net g) (oppositeCut G.net (g+f))
      (G.net.alg (region g ∩ Short.outside w))
      (oppositeCut G.net 0) (oppositeCut G.net f) (G.net.alg (rest w)))

theorem RemoteUpper.price (hc : RemoteUpper G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (p : Platform i 128 ρ s x) (U : Set Point) (ho : IsOpen U) (ht : CompactTests G.net U)
    (ha : p.F '' U ⊆ Short.outside (W ρ))
    (d : FlatBudget G (Icc (-(W ρ/256)) (W ρ/256)))
    (hd : d.test = G.net.alg (rest (W ρ))) (htop : d.height = W ρ/1024)
    {f : Profile} (hf : Direction f) (hh : HasCompactSupport f)
    (hi : ∀ y, f y ≠ 0 → y ∈ Icc (-(W ρ/256)) (W ρ/256))
    (hm : ∀ y, f y ≤ d.height)
    (he : p.F '' U ⊆ region (p.h + f)) :
    stepCost G.vacuum (oppositeCut G.net) (G.net.alg (p.F '' U)) p.h f ≤
      ENNReal.ofReal (d.rate * ∫ y, f y) := by
  obtain ⟨hs,g,hg,hl⟩ := truncate_platform p
  have hw := W_pos p.room.width
  have hsmall : Small (W ρ) f := ⟨hw,hf.continuous,hf.nonneg,
    fun y => (hm y).trans (by rw [htop]; linarith only [hw]),
    fun y hy => (abs_le.mpr (hi y hy)).trans (by linarith only [hw])⟩
  have hsub := subset_inter (he.trans (region_anti (le_add_of_nonneg_right hf.nonneg))) ha
  obtain ⟨e⟩ := moving_of_limit D p.h_continuous hs (fun n => (hg n).continuous)
    (fun n => (hg n).toRegular.subquadratic) hl hf.continuous hsmall.bounded hsub
    (fun n => hc (hg n) hsmall)
  have hap := (G.locality.opposite_le _).trans (anti (G.net.mono he))
  rw [← hd] at e
  exact (e.bound v (mapped K p ho ht) (oppositeCut_mono _ (le_add_of_nonneg_right hf.nonneg))
    hap (oppositeCut_mono _ hf.nonneg) (d.cut_apart hi hm) d.spatial).trans
      (d.bound K v (MixedCut.of_cutData D v.unit) hf hh hi hm)

theorem RemoteUpper.localTest [TopologicalSpace.SeparableSpace H] (hc : RemoteUpper G)
    (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (hi : IsolatedCost G.vacuum (planeNet G.net)) : LocalTest G a := by
  intro L ρ s x i p U ho ht ha hb
  have hρ := p.room.width
  have hs := p.room.height
  have hr := div_pos hρ hs
  let d := finite_budget K v hl hh hi (W_pos hρ)
  let q : Plate G ρ (d.rate * ρ^2) :=
    ⟨W ρ/256,div_pos (W_pos hρ) (by norm_num),d,
      le_of_eq (mul_div_cancel_right₀ _ (pow_ne_zero _ hρ.ne')).symm⟩
  refine ⟨G.net.alg U,p.roof,q.interval (x := x),d.rate*(ρ/s),le_rfl,
    q.interval_open,q.interval_mem hρ,?_,
    sub_nonneg.mpr p.above,p.continuous.sub i.g_cont,_,p.rise⟩
  refine ⟨p.bounded,min (s/(2*128)) (d.height/(ρ/s)),
    lt_min (by positivity) (div_pos d.positive hr),?_⟩
  intro f hf hc' hu hm
  have hsub := hb f hf hc' (fun y hy => (lt_min_iff.mp (hu y hy)).2.le)
    (fun y => (le_min_iff.mp (hm y)).1)
  refine ⟨(G.locality.opposite_le _).trans (anti (G.net.mono hsub)),?_⟩
  rw [frame_charge K p ho v.unit]
  have hu' (y : ℝ) (hy : p.move f y ≠ 0) : y ∈ Icc (-(W ρ/256)) (W ρ/256) := by
    have he : f (y+x) ≠ 0 := (mul_ne_zero_iff.mp hy).2
    have hb' : |y+x-x| < min q.radius (Short.width 128 * ρ) := hu (y+x) he
    rw [add_sub_cancel_right] at hb'
    exact abs_le.mp (lt_min_iff.mp hb').1.le
  have hm' (y : ℝ) : p.move f y ≤ d.height :=
    (le_div_iff₀' hr).mp (le_min_iff.mp (hm (y+x))).2
  have he : p.F '' U ⊆ region (p.h + p.move f) := by
    rw [← p.region_image]
    exact image_mono hsub
  refine (hc.price D v p U ho ht ha d rfl rfl (move_direction p hf)
    (move_compact p hc') hu' hm' he).trans_eq ?_
  rw [move_integral,mul_assoc]

end UniqueCFT.Entropy.Pressure.Budget
end
