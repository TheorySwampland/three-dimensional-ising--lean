module

public import UniqueCFT.Lattice.Strip.Window.PhysicalPatch
public import UniqueCFT.Lattice.Strip.Window.Version
public import UniqueCFT.Lattice.Strip.Window.GermVolume

/-! One density for each physical patch and magnetic realization.
Different exhausting finite windows give the same almost sure answer.
Fixing a representative on the standard disks makes all subsequent
operator formulas literally independent of the chosen exhaustion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Patch

open StripWindow.Likelihood StripWindow.Germ QFTModel.Ising3D Coupling Filter MeasureTheory

variable (u : Patch) {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} (r : UniqueCFT.Transfer.Realization ν p a μ)
    {V W : ℕ → Finset PlaneSite} {k : ℕ → ℕ}

theorem density_unique (hv : Exhausts a V) (hw : Exhausts a W)
    (q : u.Density r V) (q' : u.Density r W) :
    q.value ∘ Prod.fst =ᵐ[law μ] q'.value ∘ Prod.fst := by
  let Z (n : ℕ) := if n % 2 = 0 then V n else W n
  have hz : Exhausts a Z := by
    intro j
    filter_upwards [hv j, hw j] with n hn hn'
    intro i hi
    unfold Z
    split
    · exact hn i hi
    · exact hn' i hi
  obtain ⟨q₀⟩ := u.field_ratio r hz
  refine paired_unique q.tendsto q'.tendsto q₀.tendsto ?_ ?_
  · intro n
    have he : Z (2 * n) = V (2 * n) := by simp [Z]
    simp only [outerSites, he]
  · intro n
    have he : Z (2 * n + 1) = W (2 * n + 1) := by
      unfold Z
      exact ite_eq_right (by omega)
    simp only [outerSites, he]

def disk_ratio : u.Density r (disks r.limit.1) :=
  Classical.choice (u.field_ratio r (disks_exhaust r.limit.1))

def canonical_density := (u.disk_ratio r).value

theorem canonical_measurable : Measurable[globalGerm] (u.canonical_density r) :=
  (u.disk_ratio r).measurable

theorem canonical_positive (x) : 0 < u.canonical_density r x := (u.disk_ratio r).pos x

def canonical_ratio (hv : Exhausts a V) : u.Density r V :=
  let q := Classical.choice (u.field_ratio r hv)
  let d := u.disk_ratio r
  q.withValue d.one d.measurable d.lower d.upper
    (u.density_unique r hv (disks_exhaust r.limit.1) q d)

theorem canonical_ratio_value (hv : Exhausts a V) :
    (u.canonical_ratio r hv).value = u.canonical_density r := rfl

def density_comp (q : u.Density r V) (hk : Tendsto k atTop atTop) :
    u.Density (r.comp hk) (V ∘ k) where
  C := q.C
  one := q.one
  bound := hk.eventually q.bound
  value := q.value
  measurable := q.measurable
  lower := q.lower
  upper := q.upper
  tendsto := q.tendsto.comp hk

/-- Use the original patch density after an arbitrary further cofinal
reindexing and a new choice of exhausting windows. -/
def canonical_ratio_comp (hk : Tendsto k atTop atTop) (hv : Exhausts (a ∘ k) V) :
    u.Density (r.comp hk) V :=
  let q := Classical.choice (u.field_ratio (r.comp hk) hv)
  let d := u.density_comp r (u.disk_ratio r) hk
  let hd : Exhausts (a ∘ k) (disks r.limit.1 ∘ k) :=
    fun j => hk.eventually (disks_exhaust r.limit.1 j)
  q.withValue d.one d.measurable d.lower d.upper
    (u.density_unique (r.comp hk) hv hd q d)

theorem canonical_ratio_comp_value (hk : Tendsto k atTop atTop) (hv : Exhausts (a ∘ k) V) :
    (u.canonical_ratio_comp r hk hv).value = u.canonical_density r := rfl

end UniqueCFT.Entropy.Planar.Patch
end
