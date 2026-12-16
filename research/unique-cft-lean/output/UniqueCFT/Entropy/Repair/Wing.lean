module

public import UniqueCFT.Entropy.Repair.Mismatch

/-! The signed wing errors are controlled by one geometric change of
conditioning region. The sine test gains the angular cutoff; the cosine
test will be multiplied by the small rotational arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep Set MeasureTheory Filter Real

variable {S : Finset Site → ℝ} {A B : Set ℂ} {M N s δ β : ℝ}

theorem mismatch_nonneg (S : Finset Site → ℝ) (A B : Set ℂ) (N : ℝ) (hs : 0 ≤ s) (β : ℝ) :
    0 ≤ mismatch S A B N s β :=
  mul_nonneg (mul_nonneg (sq_nonneg _) hs) (integral_nonneg fun _ => abs_nonneg _)

/-- Cost in area units, without either the moment weight or the lever.
The comparison always reads the active side of the reference as positive. -/
def change (S : Finset Site → ℝ) (A : Set ℂ) (N : ℝ) (p : Plane)
    (θ s δ u β : ℝ) : ℝ :=
  mismatch S (localSide A N p θ s δ) (Shoulder.joint (N*|s|) β (N*u) β) N |s| β

theorem change_nonneg (S : Finset Site → ℝ) (A : Set ℂ) (N : ℝ) (p : Plane)
    (θ s δ u β : ℝ) : 0 ≤ change S A N p θ s δ u β :=
  mismatch_nonneg _ _ _ _ (abs_nonneg _) _

theorem wing (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (g : CapGraph) (p : Plane) (θ u : ℝ)
    (hn : 0 < N) (hs : s ≠ 0) (hd : δ = -1 ∨ δ = 1)
    (hb : 0 ≤ β) (hp : β < π) :
    let f := (field h.site g N).wing p θ s δ β
    let E := change S g.body N p θ s δ u β
    |f.sine - Shoulder.moment S N |s| u β sin| ≤ β / 2 * E ∧
    |f.cosine - Shoulder.moment S N |s| u β cos| ≤ E := by
  let A := localSide g.body N p θ s δ
  let B := Shoulder.joint (N*|s|) β (N*u) β
  have ha : MeasurableSet A := measurable_side g.measurable_body _ _ _ _ _
  have hu : MeasurableSet B := Shoulder.joint_measurableSet _ _ _ _
  have hw : ∀ t ∈ Ioc (0 : ℝ) (β/2), |sin t| ≤ β/2 := fun t ht =>
    abs_sin_le_abs.trans ((abs_of_pos ht.1).trans_le ht.2)
  have h₁ := mismatch_bound h.site ha hu N (abs_nonneg s) measurable_sin abs_sin_le_one hw
  have h₂ := mismatch_bound (β := β) h.site ha hu N (abs_nonneg s) measurable_cos abs_cos_le_one
    (fun t _ => abs_cos_le_one t)
  rw [one_mul] at h₂
  have hm (k : ℝ → ℝ) : reading S B N |s| β k = Shoulder.moment S N |s| u β k :=
    reading_joint S N |s| u hb k
  have hl : ((field h.site g N).wing p θ s δ β).sine = reading S A N |s| β sin :=
    reading_side h hf he g p θ hn hs hd hb hp sin
  have hr : ((field h.site g N).wing p θ s δ β).cosine = reading S A N |s| β cos :=
    reading_side h hf he g p θ hn hs hd hb hp cos
  rw [hm, ← hl] at h₁
  rw [hm, ← hr] at h₂
  exact ⟨h₁,h₂⟩

theorem baseline_sine (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S) (u : ℝ)
    (hn : 0 < N) (hs : 0 < s) (hb : 0 < β) (hp : β < π) {D : ℝ} (hd : 0 ≤ D) :
    (Shoulder.reference h hf hn hs u hb hp hd).reference = Shoulder.moment S N s u β sin :=
  Shoulder.wedge_reference h hn hs u hb hp

theorem baseline_bulk (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (g : CapGraph) (u : ℝ) (hn : 0 < N) (hs : 0 < s) (hb : 0 < β) (hp : β < π)
    {D : ℝ} (hd : 0 ≤ D) :
    (Shoulder.reference h hf hn hs u hb hp hd).bulk = (field h.site g N).bulk s := by
  simp only [Shoulder.reference, Shoulder.wedge, Shoulder.tail, SineWedge.bulk,
    field, RepairField.bulk, contactRate, stripGap]
  ring

theorem baseline_excess (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (g : CapGraph) (u : ℝ) (hn : 0 < N) (hs : 0 < s) (hb : 0 < β) (hp : β < π)
    {D : ℝ} (hd : 0 ≤ D) :
    (Shoulder.reference h hf hn hs u hb hp hd).excess =
      D * (Shoulder.moment S N s u β sin - (field h.site g N).bulk s) := by
  rw [SineReference.excess, baseline_sine, baseline_bulk h hf g]
  rfl

end UniqueCFT.Entropy.Repair
end
