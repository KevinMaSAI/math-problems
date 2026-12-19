import MathProblems.DoubledGraphs.CycleChord
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace DoubledGraphs
open scoped BigOperators
/-- The exact edge count follows from the degree formulas and handshaking. -/
theorem family_card_edges {k : ℕ} (hk : 2 ≤ k) :
    (familyGraph k).edgeFinset.card = 2*k^2-k-2 := by
  classical
  let t : Fin (2*k+1) := ⟨2, by omega⟩
  have hpoint (x : Fin (2*k+1)) :
      (familyGraph k).degree x +
        ((if x = 0 then 1 else 0) + (if x = t then 1 else 0)) = 2*k-2 := by
    have hx := x.isLt
    rw [family_degree hk]
    simp only [Fin.ext_iff, label_zero_val]
    change (if x.val = 0 ∨ x.val = 2 then 2*k-3 else 2*k-2) +
      ((if x.val = 0 then 1 else 0) + (if x.val = 2 then 1 else 0)) = 2*k-2
    split_ifs <;> omega
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (2*k+1))) = _)
    (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin] at hs
  simp [SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  have he : 2*k^2-k-2 + k + 2 = 2*k^2 := by
    have h : k*k ≥ 2*k := by
      nlinarith [Nat.mul_le_mul_left k hk]
    have : k + 2 ≤ 2*k^2 := by nlinarith
    omega
  have hd : 2*k-2 + 2 = 2*k := by omega
  nlinarith

/-- Every member of the family is connected, including the five-vertex path. -/
theorem family_connected {k : ℕ} (hk : 2 ≤ k) :
    (familyGraph k).Connected := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk'
  · have e13 : (familyGraph 2).Adj 1 3 := by decide
    have e14 : (familyGraph 2).Adj 1 4 := by decide
    have e30 : (familyGraph 2).Adj 3 0 := by decide
    have e42 : (familyGraph 2).Adj 4 2 := by decide
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨1, ?_⟩
    intro x
    fin_cases x
    · exact e13.reachable.trans e30.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact e14.reachable.trans e42.reachable
    · exact e13.reachable
    · exact e14.reachable
  · let G := familyGraph k
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨(0 : Fin (2*k+1))⟩⟩
    intro x y
    by_cases hxy : x = y
    · subst y
      exact SimpleGraph.Reachable.refl _
    by_cases hadj : G.Adj x y
    · exact hadj.reachable
    let nx := G.neighborFinset x
    let ny := G.neighborFinset y
    have hc : ∃ z, z ∈ nx ∧ z ∈ ny := by
      by_contra! h
      have hdisj : Disjoint nx ny := Finset.disjoint_left.mpr (fun {z} hz1 hz2 => h z hz1 hz2)
      let s := ((Finset.univ : Finset (Fin (2*k+1))).erase x).erase y
      have hsub : nx ∪ ny ⊆ s := by
        intro z hz
        simp only [s, Finset.mem_erase, Finset.mem_univ, and_true]
        rcases Finset.mem_union.mp hz with hx | hy
        · have hx' : G.Adj x z := by simpa only [nx, SimpleGraph.mem_neighborFinset] using hx
          exact ⟨fun hzy => hadj (hzy ▸ hx'), hx'.ne.symm⟩
        · have hy' : G.Adj y z := by simpa only [ny, SimpleGraph.mem_neighborFinset] using hy
          exact ⟨hy'.ne.symm, fun hzx => hadj (hzx ▸ hy'.symm)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      have hsz : s.card = 2*k+1-2 := by
        dsimp [s]
        rw [Finset.card_erase_of_mem (by simpa using (fun h : y = x => hxy h.symm)), Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
      have hcx : nx.card = (familyGraph k).degree x := rfl
      have hcy : ny.card = (familyGraph k).degree y := rfl
      rw [hcx, hcy, hsz, family_degree hk, family_degree hk] at hcard
      split_ifs at hcard <;> omega
    rcases hc with ⟨z, hzx, hzy⟩
    have hzx' : G.Adj x z := by simpa only [nx, SimpleGraph.mem_neighborFinset] using hzx
    have hzy' : G.Adj y z := by simpa only [ny, SimpleGraph.mem_neighborFinset] using hzy
    exact hzx'.reachable.trans
      hzy'.symm.reachable

end DoubledGraphs
