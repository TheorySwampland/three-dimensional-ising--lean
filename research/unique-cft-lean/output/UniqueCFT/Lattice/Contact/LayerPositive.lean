module

public import UniqueCFT.Lattice.Contact.Layer
public import UniqueCFT.Lattice.Contact.Positive

/-! A simultaneous two-layer pinning estimate. It retains both original
correlations separately, so one can use it before imposing any symmetry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

universe u
variable {V : Type u} [DecidableEq V] {S : Finset V} {v : Bool × V}

/-- The two copies of a set of sites. -/
def bothSheets (S : Finset V) : Finset (Bool × V) :=
  S.map (sheet true) ∪ S.map (sheet false)

omit [DecidableEq V] in
@[simp] theorem sheet_apply (b : Bool) (x : V) : sheet b x = (b, x) := rfl

@[simp] theorem mem_bothSheets : v ∈ bothSheets S ↔ v.2 ∈ S := by
  rcases v with ⟨b, x⟩
  cases b <;> simp [bothSheets, Finset.mem_map]

theorem on_bothSheets (σ : Bool × V → Bool) (S : Finset V) :
    (fun i : ↥(bothSheets S) => σ i.val) = (fun _ => true) ↔
      ∀ i ∈ S, σ (true, i) = true ∧ σ (false, i) = true := by
  constructor
  · intro h i hi
    exact ⟨congrFun h ⟨(true, i), mem_bothSheets.mpr hi⟩,
      congrFun h ⟨(false, i), mem_bothSheets.mpr hi⟩⟩
  · intro h
    funext i
    rcases i with ⟨⟨b, i⟩, hi⟩
    have hh := h i (mem_bothSheets.mp hi)
    cases b
    · exact hh.2
    · exact hh.1

variable [Fintype V] {J : V → V → ℝ} {k : V → ℝ}
    {a : Site → V} {o : Site} {K D s : ℕ} {C : ℝ} {ν : CriticalState} {x : V}

/-- Either exterior spin is bounded by the sum of the unperturbed
correlations to the two layers at every even site of the enlarged cube. -/
theorem MeanBound.layer_plus (m : MeanBound.{u} ν K D C)
    (hJ : ∀ i j, 0 ≤ J i j) (hk : 0 ≤ k) (hs : 0 < s)
    (H : Intact J a o (K * s)) (hx : Outside a o (K * s) x)
    (hinner : ∀ i, latticeRadius (i - o) ≤ K * s → k (a i) = 0)
    (hS : ∀ v ∈ S, ∃ i, latticeRadius (i - o) ≤ s ∧ a i = v)
    (b : Bool) :
    plusMean (layer J k) (bothSheets S) (b, x) ≤ C / volumeScale ν s *
      ∑ i ∈ evenCube o (3 * (D * s)),
        (correlation (layer J k) 0 (b, x) (true, a i) +
         correlation (layer J k) 0 (b, x) (false, a i)) := by
  have hup (c : Bool) (v : Bool × V) (hv : v ∈ S.map (sheet c)) :
      ∃ i, latticeRadius (i - o) ≤ s ∧ (c, a i) = v := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨i, hi, rfl⟩ := hS y hy
    exact ⟨i, hi, rfl⟩
  unfold bothSheets
  exact m.plus_union (S := S.map (sheet true)) (T := S.map (sheet false))
    (a := fun i => (true, a i)) (b := fun i => (false, a i)) (x := (b, x))
    (layer_nonneg hJ hk) hs
    (H.layer hinner true) (hx.sheet true b) (H.layer hinner false) (hx.sheet false b)
    (hup true) (hup false)

end UniqueCFT.Contact
end
