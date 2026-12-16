module

public import UniqueCFT.Entropy.Repair.Join.Cover
public import UniqueCFT.Selection.Loop.Join.Mean
public import UniqueCFT.Selection.Loop.Join.Majorant
import Mathlib.Tactic.Linarith

/-! Sum the eight actual half-arcs and compare each one on the
original test law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Join

open Set MeasureTheory Filter Real Entropy Entropy.Sweep Entropy.Repair
open UniqueCFT.Geometry UniqueCFT.Geometry.RepairField UniqueCFT.Geometry.FourArc
open Entropy.Repair.Join Entropy.Repair.Join.Half AngularProbe

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {S : Finset Site → ℝ}
    {M c : ℝ}

def halfPrice (h : Half) (Q : AngularProbe P Ω) (d : LoopData P S M) (b : RepairAperture P)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  let R := innerRadius u z
  let r := capRadius u z
  let a := b.angle ij.1
  a * ((R+r) * (field d.entropy.site (patch b t ij z) (exp u)).halfMass
    (h.vertex R r a) (h.start a) (h.signed R r) h.dir (Q.cutoff ij z) (h.length a))

def referencePrice (h : Half) (Q : AngularProbe P Ω) (S : Finset Site → ℝ)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  let R := innerRadius u z
  let r := capRadius u z
  referenceCost S (exp u) |h.signed R r| (h.other R r) (Q.cutoff ij z)

theorem inside_eq (Q : AngularProbe P Ω) (d : LoopData P S M) (b : RepairAperture P)
    (t : ℕ → ℝ) :
    Q.insidePrice d b t = fun ij z =>
      (halfPrice arc₀ Q d b t ij z + halfPrice back₀ Q d b t ij z) +
      (halfPrice arc₁ Q d b t ij z + halfPrice back₁ Q d b t ij z) +
      (halfPrice arc₂ Q d b t ij z + halfPrice back₂ Q d b t ij z) +
      (halfPrice arc₃ Q d b t ij z + halfPrice back₃ Q d b t ij z) := by
  have hm (u v : Plane) : opening u v = opening v u := abs_sub_comm _ _
  funext ij z
  simp only [insidePrice,halfPrice,RepairAperture.atPair,Repair.interior,Repair.halves,
    arc₀,arc₁,arc₂,arc₃,back₀,back₁,back₂,back₃,signed,Half.length,
    Bool.false_eq_true,ite_false,ite_true,mul_add,hm]

theorem half_bound (Q : AngularProbe P Ω) (d : LoopData P S M) (he : ExteriorDecay S)
    (h : Half) (hw : h.Sized) (b : RepairAperture P) (t : ℕ → ℝ)
    (hc : 1 ≤ c) (hb : b.angle =ᶠ[atTop] (fun i => c * P.scale i)) :
    ∀ᶠ ij in iteratedTail, ∀ᵐ z ∂Q.law t ij, halfPrice h Q d b t ij z ≤
      ∑ i ∈ Finset.range (count c), (4*c * referencePrice h Q S t ij z +
        price (h.link (h.mark c i)) Q S b t ij z) := by
  have ht : Tendsto (Prod.fst : ℕ × ℕ → ℕ) iteratedTail atTop :=
    tendsto_fst.mono_left curry_le_prod
  filter_upwards [ht.eventually hb] with ij hj
  apply Eventually.of_forall
  intro z
  have hp := (Q.cutoff_mem ij z).1
  have hl : Q.cutoff ij z ≤ b.angle ij.1 := by
    rw [hj]
    linarith only [(Q.cutoff_bound ij z).2,(P.admissible ij.1).1,
      le_mul_of_one_le_left (P.admissible ij.1).1.le hc]
  have hu : b.angle ij.1 ≤ 4*c*Q.cutoff ij z := by
    have hh : P.scale ij.1/4 ≤ Q.cutoff ij z := (Splice.angle_range Q ij.1 z.2).1
    rw [hj]
    linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)]
  exact h.cover hw d.entropy d.flip he (exp_pos (t ij.2))
    (inner_pos _ z) (cap_pos _ z) (patch_chart (mul_pos (exp_pos (t ij.2)) (inner_pos _ z))
      (mul_pos (exp_pos (t ij.2)) (cap_pos _ z)) (b.tiny ij.1)) hp
    ((Q.cutoff_mem ij z).2.trans_lt d.balance.angle) hl hc hu

end UniqueCFT.Selection.Loop.Join
end
