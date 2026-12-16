module

public import UniqueCFT.Selection.Loop.Replacement
import Mathlib.Tactic.Ring

/-! Split the actual price of a four-arc experiment into the start,
the three internal contacts, the exit contact and the interior.
All pieces retain the same physical sample and the same aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter MeasureTheory Set Real UniqueCFT.Geometry UniqueCFT.Geometry.FourArc
open Entropy Entropy.Sweep

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile}
    {S : Finset Site → ℝ} {M : ℝ} {ι : Type*} {l : Filter ι}
    {μ : ι → Measure Ω} {f g : ι → Ω → ℝ}

theorem VanishingMajorant.add (hf : VanishingMajorant l μ f) (hg : VanishingMajorant l μ g) :
    VanishingMajorant l μ (fun i x => f i x + g i x) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨_,hu.add hv,?_⟩
  filter_upwards [hu',hv'] with i hi hj
  filter_upwards [hi,hj] with x hx hy
  exact add_le_add hx hy

namespace AngularProbe

variable (Q : AngularProbe P Ω) (h : LoopData P S M) (a : RepairAperture P) (t : ℕ → ℝ)

def patch (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  Repair.chart (mul_pos (exp_pos u) (inner_pos u z))
    (mul_pos (exp_pos u) (cap_pos u z)) (a.tiny ij.1)

def lowerPrice (_h : LoopData P S M) (a : RepairAperture P) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  Repair.lowerLoss S (patch a t ij z).body (exp u) (innerRadius u z) (capRadius u z)
    (a.atPair ij) (Q.cutoff ij z)

def oppositePrice (_h : LoopData P S M) (a : RepairAperture P) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  let R := innerRadius u z
  let r := capRadius u z
  let b := a.atPair ij
  let J := Repair.jointLoss S (patch a t ij z).body (exp u) R r
  J (p₁ R r b) (n₁ b) (-1) b (Q.cutoff ij z) +
    J (p₂ R r b) (n₂ b) 1 b (Q.cutoff ij z) +
    J (p₃ R r b) (n₃ b) (-1) b (Q.cutoff ij z)

def exitPrice (_h : LoopData P S M) (a : RepairAperture P) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  Repair.exitLoss S (patch a t ij z).body (exp u) (innerRadius u z) (capRadius u z)
    (a.atPair ij) (Q.cutoff ij z)

def insidePrice (ij : ℕ × ℕ) (z : Sample Ω) :=
  let u := t ij.2
  let R := innerRadius u z
  let r := capRadius u z
  a.atPair ij * ((R+r) * Repair.interior (Repair.field h.entropy.site (patch a t ij z) (exp u))
    R r (a.atPair ij) (Q.cutoff ij z))

theorem repairPrice_split :
    Q.repairPrice h a t = fun ij z => Q.lowerPrice h a t ij z +
      Q.oppositePrice h a t ij z + Q.exitPrice h a t ij z + Q.insidePrice h a t ij z := by
  funext ij z
  simp only [repairPrice,Repair.price,Repair.edgeCost,lowerPrice,oppositePrice,exitPrice,
    insidePrice,patch,add_assoc]

variable {Q h a t}

theorem repairPrice_small
    (hl : VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice h a t))
    (ho : VanishingMajorant iteratedTail (Q.law t) (Q.oppositePrice h a t))
    (he : VanishingMajorant iteratedTail (Q.law t) (Q.exitPrice h a t))
    (hi : VanishingMajorant iteratedTail (Q.law t) (Q.insidePrice h a t)) :
    VanishingMajorant iteratedTail (Q.law t) (Q.repairPrice h a t) := by
  rw [repairPrice_split]
  exact ((hl.add ho).add he).add hi

end AngularProbe
end UniqueCFT.Selection
end
