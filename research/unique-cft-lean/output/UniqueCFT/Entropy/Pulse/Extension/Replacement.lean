module

public import UniqueCFT.Entropy.Pulse.Extension.Padding
import Mathlib.Tactic.Linarith

/-! A horizontal pair has exactly the charge of its flat replacements
plus the defect of the signed cap functional. The identity requires
only the marked-segment law, before any growth estimate on the table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Path

theorem Local.straight_charge {d : Path → Path → ℝ} {I : Path → ℝ}
    (hl : Local (net d I)) (hm : MergeLaw d) (hz : ∀ m, I (flats m) = 0)
    {p q : Path} {m n : ℕ} (hp : endpoint (flats m) = endpoint p)
    (hq : endpoint (flats n) = endpoint q) :
    d p q = d (flats m) (flats n) + I (p++q) - I p - I q := by
  have hq' : Straight q := ⟨_,hq.symm.trans (endpoint_flats n)⟩
  have h₁ := hl hp [] q [] [] ((straight_flats m).append hq')
    (by simpa only [List.nil_append,List.append_nil] using straight_flats m)
  have h₂ := hl hq (flats m) [] [] []
    (by simpa only [List.append_nil] using (straight_flats m).append (straight_flats n))
    (by simpa only [List.nil_append,List.append_nil] using straight_flats n)
  have h₃ : I (flats m ++ flats n) = 0 := by
    rw [flats,flats,List.replicate_append_replicate]
    exact hz _
  simp only [List.nil_append,List.append_nil,net,hm.cost_append,hz,h₃] at h₁ h₂
  linarith only [h₁,h₂]

end UniqueCFT.Entropy.PulseWord.Path

namespace UniqueCFT.Entropy.Pulse.Stages

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Sweep
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {Ω : H} {R h τ k g : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R}
    {s : Speed R h τ k} {d : RailSchedule N Ω R} {v : Vacuum Ω}
    (hpair : Stages c V s d v)
    (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k)
    (hd : TubeDuality N s) (hf : ContactBound Ω (planeNet N) R g)

include hpair hr hg hd hf

theorem synchronized_of_contact : Synchronized c V s d v := by
  have he := hpair.full_finite hr hg hd hf
  have ha : Approximable (N.alg ∅) := by
    have h := spatial_approximable (c.cuts.test_left [])
    rwa [pathArm_nil] at h
  let z := EmptyTest.of_net N ha
  intro p q hp l r l' r' hw hw'
  obtain ⟨A,B,hA,hB,x,y,hxy⟩ := hpair hp l r l' r' hw hw'
  have hi : finiteLoss (x.placement d v) (y.placement d v) (x.first,y.first) :=
    ⟨(x.first_finite hr hg hd hw).mpr ⟨he _ _,he _ _⟩,
      (y.first_finite hr hg hd hw').mpr ⟨he _ _,he _ _⟩⟩
  exact ⟨A,B,hA,hB,x,y,LocalAlterations.of_chain (hxy.exact_steps v z
    (c.station V l p r).initial (c.station V l' p r').initial hi)⟩

theorem local_of_contact :
    Path.Local (Path.net (fun p q => (full N Ω R h τ k p q).toReal) (d.scale v s).signed) := by
  have he := hpair.full_finite hr hg hd hf
  have hs : Synchronized c V s d v := hpair.synchronized_of_contact hr hg hd hf
  have ho : Path.Openings (spatialGain Ω) (fun p q => (full N Ω R h τ k p q).toReal)
      (d.scale v s).signed := Insertions.openings (Synchronized.insertions hs hr hg he hd)
    c.cuts v he
  intro p q hpq
  exact Path.Openings.local ho v.chain v.dual
    (v.chain.mergeLaw v.symmetric (c.cuts.realizes v) he) hpq

end UniqueCFT.Entropy.Pulse.Stages
end
