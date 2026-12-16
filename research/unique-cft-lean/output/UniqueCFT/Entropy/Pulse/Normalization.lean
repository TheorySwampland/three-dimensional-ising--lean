module

public import UniqueCFT.Entropy.Pulse.Insertion
public import UniqueCFT.Entropy.Pulse.Guarded
public import UniqueCFT.Entropy.Pulse.Run

/-!
# The signed cost of a straight-ended word

For each length choose a family of admissible profiles containing
the flat pair and all the actual trajectories. The normalization only
uses inclusion charges and automatically vanishes on all flat words.
A local substitution need only preserve the two profile functions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {R h τ k L : ℝ} {s : Speed R h τ k}
    {P : ∀ L : ℝ, Rails (2*R) L → Prop}

structure Normalization (Ω : H) (s : Speed R h τ k) (P : ∀ L : ℝ, Rails (2*R) L → Prop) where
  family : ∀ L, RailFamily Ω (Subtype (P L))
  flat : ∀ {L : ℝ} (hL : 0 ≤ L), P L (Rails.flat (mul_pos two_pos s.radius) hL)
  member : ∀ {w : Path} (hw : Path.Straight w), P _ (s.rails hw)

namespace Normalization

/-- Use the genuine pair of null profiles, with the shoulders supplied
by the speed and the smoothing parameter. -/
def guarded (s : Speed R h τ k)
    (f : ∀ L, RailFamily Ω (Rails.GuardedPair (2*R) L)) :
    Normalization Ω s (fun _ => Rails.Guarded) where
  family := f
  flat := Rails.guarded_flat _
  member := fun hw => s.guarded hw

variable (d : Normalization Ω s P)

def reference (hL : 0 ≤ L) : Subtype (P L) :=
  ⟨Rails.flat (mul_pos two_pos s.radius) hL, d.flat hL⟩

def profile {w : Path} (hw : Path.Straight w) : Subtype (P (duration h w)) :=
  ⟨s.rails hw, d.member hw⟩

open Classical in
def signed (w : Path) : ℝ :=
  if hw : Path.Straight w then
    (d.family _).signed (d.reference (duration_nonneg s.step.le w)) (d.profile hw)
  else 0

private theorem rail_ext {i j : Rails (2*R) L} (hg : i.g = j.g) (hk : i.k = j.k) :
    i = j := by
  cases i
  cases j
  simp only at hg hk
  cases hg
  cases hk
  rfl

/-- Read an arbitrary representation of the same profiles. This avoids
transporting a dependent pair of rails along the duration equality. -/
theorem signed_eq {w : Path} (hw : Path.Straight w) (hl : duration h w = L)
    {i : Subtype (P L)} (hg : i.val.g = s.upperProfile w) (hk : i.val.k = s.lowerProfile w) :
    d.signed w = (d.family L).signed (d.reference i.val.length) i := by
  subst L
  have hi : i = d.profile hw := Subtype.ext (rail_ext hg hk)
  rw [signed, dite_eq_left hw, hi]

theorem flat_zero (n : ℕ) : d.signed (Path.flats n) = 0 := by
  obtain ⟨_,hb,hc⟩ := trajectory_flats h τ k n
  have he (x : ℝ) := s.profiles_flat (Path.flats n) (x := x) (congrFun hb x) (congrFun hc x)
  let z := d.reference (duration_nonneg s.step.le (Path.flats n))
  rw [d.signed_eq (Path.straight_flats n) rfl (i := z)
    (funext fun x => (he x).1.symm) (funext fun x => (he x).2.symm)]
  exact (d.family _).signed_self z

variable {ι : Type*} [Preorder ι] {A B : Path → VonNeumannAlgebra H}
    {D : VonNeumannAlgebra H} {u : Path → Motion H} {l p q r : Path}

/-- Any monotone parameterization of the local changes with common
lower bounds inherits the required correction from the global charges. -/
theorem insertion (v : Vacuum Ω) (f : ι → Subtype (P L)) (hf : Monotone f)
    (hc : ∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j)
    {a : Placement ((d.family L).pull f hf hc)} {i j : ι}
    (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hl : duration h (l++p++r) = L)
    (hg : (f i).val.g = s.upperProfile (l++p++r))
    (hk : (f i).val.k = s.lowerProfile (l++p++r))
    (hg' : (f j).val.g = s.upperProfile (l++q++r))
    (hk' : (f j).val.k = s.lowerProfile (l++q++r))
    (hm : ∃ m, Located a A D B u l p r i m ∧ Located a A D B u l q r j m) :
    Insertion a A D B u d.signed l p q r i j := by
  have eq := Path.endpoint_wrap he l r
  have hw' : Path.Straight (l++q++r) := by
    obtain ⟨n,hn⟩ := hw
    exact ⟨n,eq.symm.trans hn⟩
  have hl' : duration h (l++q++r) = L := by rw [duration, ← eq]; exact hl
  refine ⟨hm, ?_⟩
  rw [d.signed_eq hw hl hg hk, d.signed_eq hw' hl' hg' hk']
  exact (d.family L).signed_pull v f hf hc (d.reference (f i).val.length) i j

end Normalization
end UniqueCFT.Entropy.Pulse
end
