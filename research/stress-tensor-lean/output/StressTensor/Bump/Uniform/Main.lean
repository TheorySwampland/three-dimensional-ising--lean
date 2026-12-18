module

public import StressTensor.Bump.Uniform.Bound

/-! Uniform finite order on a prescribed compact set. The functionals
only need to be linear on tests supported on that same set. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : Set (Point 2)} {tf : Bool} {ι : Type*} {L : ι → Reading}
    {S : Reading} {l : Filter ι}

/-- Linearity is tested on the given support, with no global extension. -/
def LocalLinear (S : Reading) (K : Set (Point 2)) : Prop :=
  ∀ H G, IsTensorTest H → IsTensorTest G → tsupport H ⊆ K → tsupport G ⊆ K →
    ∀ c : ℝ, S (fun x => H x - c • G x) = S H - c * S G

theorem test_of_support {H : Window} (h : IsTensorTest H) (hs : tsupport H ⊆ K) :
    Test K false H :=
  ⟨h, hs, fun ht => by cases ht⟩

theorem LocalLinear.linearOn (h : LocalLinear S K) : LinearOn S K false :=
  fun F G hF hG => h F G hF.smooth hG.smooth hF.support hG.support

theorem order_iff : FiniteOrder S K false ↔ ∃ N, Mollifier.Order S K N := by
  constructor
  · rintro ⟨N, C, hC, hb⟩
    exact ⟨N, C, hC, fun H hH hs => hb H (test_of_support hH hs)⟩
  · rintro ⟨N, C, hC, hb⟩
    exact ⟨N, C, hC, fun H hH => hb H hH.smooth hH.support⟩

/-- Common order and constant. The index set can be arbitrary. -/
theorem uniform_order (hK : IsCompact K)
    (hL : ∀ i, LocalLinear (L i) K) (ho : ∀ i, ∃ N, Mollifier.Order (L i) K N)
    (hb : ∀ H, IsTensorTest H → tsupport H ⊆ K → ∃ C : ℝ, ∀ i, |L i H| ≤ C) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i H, IsTensorTest H → tsupport H ⊆ K →
      ∀ b : ℝ, 0 ≤ b → (∀ (j k : Fin 3) (n : ℕ), n ≤ N → ∀ x : Point 2,
        ‖iteratedFDeriv ℝ n (fun y => H y j k) x‖ ≤ b) → |L i H| ≤ C * b := by
  obtain ⟨N, C, hC, h⟩ := uniform_bound (L := L) hK (fun i => (hL i).linearOn)
    (fun i => order_iff.mpr (ho i)) (fun H hH => hb H hH.smooth hH.support)
  exact ⟨N, C, hC, fun i H hH hs => h i H (test_of_support hH hs)⟩

variable [l.IsCountablyGenerated] [l.NeBot]

/-- To bound a previously identified pointwise limit one may choose any
sequence running along the filter. All bounds are confined to K. -/
theorem regular_limit (hK : IsCompact K)
    (h : ∀ᶠ i in l, LinearOn (L i) K tf ∧ FiniteOrder (L i) K tf)
    (ht : ∀ H, Test K tf H → Tendsto (fun i => L i H) l (𝓝 (S H))) :
    LinearOn S K tf ∧ FiniteOrder S K tf := by
  obtain ⟨a, ha⟩ := exists_seq_tendsto l
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ha.eventually h)
  let U : ℕ → Reading := fun j => L (a (j + n))
  have hu (j : ℕ) : LinearOn (U j) K tf ∧ FiniteOrder (U j) K tf :=
    hn (j + n) (Nat.le_add_left n j)
  have hlim (H) (hH : Test K tf H) : Tendsto (fun j => U j H) atTop (𝓝 (S H)) :=
    (ht H hH).comp (ha.comp (tendsto_add_atTop_nat n))
  exact ⟨linear_limit (fun j => (hu j).1) hlim,
    finite_order_limit hK (fun j => (hu j).1) (fun j => (hu j).2) hlim⟩

theorem order_limit_eventually (hK : IsCompact K)
    (h : ∀ᶠ i in l, LocalLinear (L i) K ∧ ∃ N, Mollifier.Order (L i) K N)
    (ht : ∀ H, IsTensorTest H → tsupport H ⊆ K → Tendsto (fun i => L i H) l (𝓝 (S H))) :
    LocalLinear S K ∧ ∃ N, Mollifier.Order S K N := by
  obtain ⟨hl, ho⟩ := regular_limit (L := L) (S := S) hK
    (h.mono fun _ hi => ⟨hi.1.linearOn, order_iff.mpr hi.2⟩)
    (fun H hH => ht H hH.smooth hH.support)
  exact ⟨fun F G hF hG hs ht => hl F G (test_of_support hF hs) (test_of_support hG ht),
    order_iff.mp ho⟩

theorem order_limit (hK : IsCompact K)
    (hL : ∀ i, LocalLinear (L i) K) (ho : ∀ i, ∃ N, Mollifier.Order (L i) K N)
    (ht : ∀ H, IsTensorTest H → tsupport H ⊆ K → Tendsto (fun i => L i H) l (𝓝 (S H))) :
    ∃ N, Mollifier.Order S K N :=
  (order_limit_eventually (L := L) hK (.of_forall fun i => ⟨hL i, ho i⟩) ht).2

end StressTensor.Bump.Uniform
end
