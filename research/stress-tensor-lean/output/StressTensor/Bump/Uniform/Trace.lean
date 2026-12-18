module

public import StressTensor.Bump.Uniform.Main
public import StressTensor.Lower.Radial.Local

/-! A local response on traceless tests needs no preliminary extension
to traceful windows in order to admit a common finite-order bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation
open scoped Topology

variable {K : Set (Point 2)} {ι : Type*} {L : ι → Reading} {S : Reading} {l : Filter ι}

theorem trace_test_iff {H : Window} : Test K true H ↔ Lower.Radial.Test K H :=
  ⟨fun h => ⟨h.smooth, h.support, h.trace rfl⟩, fun h => ⟨h.smooth, h.support, fun _ => h.trace⟩⟩

theorem trace_iff : (∃ N, Lower.Radial.Local S K N) ↔ LinearOn S K true ∧ FiniteOrder S K true := by
  constructor
  · rintro ⟨N, hl, C, hC, h⟩
    exact ⟨fun F G hF hG => hl F G (trace_test_iff.mp hF) (trace_test_iff.mp hG),
      N, C, hC, fun H hH => h H (trace_test_iff.mp hH)⟩
  · rintro ⟨hl, N, C, hC, h⟩
    exact ⟨N, fun F G hF hG => hl F G (trace_test_iff.mpr hF) (trace_test_iff.mpr hG),
      C, hC, fun H hH => h H (trace_test_iff.mpr hH)⟩

theorem trace_uniform (hK : IsCompact K) (h : ∀ i, ∃ N, Lower.Radial.Local (L i) K N)
    (hb : ∀ H, Lower.Radial.Test K H → ∃ C : ℝ, ∀ i, |L i H| ≤ C) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i H, Lower.Radial.Test K H →
      ∀ b : ℝ, 0 ≤ b → Jets H N b → |L i H| ≤ C * b := by
  have hm (i) := trace_iff.mp (h i)
  obtain ⟨N, C, hC, h⟩ := uniform_bound (L := L) hK (fun i => (hm i).1) (fun i => (hm i).2)
    (fun H hH => hb H (trace_test_iff.mp hH))
  exact ⟨N, C, hC, fun i H hH => h i H (trace_test_iff.mpr hH)⟩

theorem trace_limit [l.IsCountablyGenerated] [l.NeBot] (hK : IsCompact K)
    (h : ∀ᶠ i in l, ∃ N, Lower.Radial.Local (L i) K N)
    (ht : ∀ H, Lower.Radial.Test K H → Tendsto (fun i => L i H) l (𝓝 (S H))) :
    ∃ N, Lower.Radial.Local S K N :=
  trace_iff.mpr (regular_limit (L := L) hK (h.mono fun _ hi => trace_iff.mp hi)
    (fun H hH => ht H (trace_test_iff.mp hH)))

end StressTensor.Bump.Uniform
end
