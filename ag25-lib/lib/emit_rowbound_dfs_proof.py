#!/usr/bin/env python3
# tool: whole-file Lean proof of AG25 'rows bound' pieces  ∀ S : Finset (Fin 30), K ≤ S.card → (rows S).card ≤ T  (rows S = rows zero on every column of S, M = the 25 row masks of the statement): pruned bitmask DFS over column sets (include/exclude, popcount prune via Nat.rec), split into decide +kernel leaves of <= CAP DFS nodes joined by a proved step lemma, soundness lemma g_sound/f_sound to the Finset statement
# in: --pack TASK/pack.json [--cap 4000] --out OUT.lean   (K, T, M and the theorem header are read from pack write.proof; checks truth first in Python)   out: OUT.lean (import Mathlib), prints nodes / theorems; exit 3 = statement false (prints a witness), 4 = shape not matched
# by: w5 2026-12-21 (5265bac18a2e: K=T=7, 727k nodes, 383 leaves, compile 503 s user at load 20)
import sys, json, re, argparse
TPL = {"pre": "import Mathlib\nopen Finset\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnamespace W5C7\n\ndef zl : List ℕ := [32472030,31389629,29224827,24895223,16236015,16510910,31973245,31407867,29293047,25032655,25083774,16644861,32241147,30928855,29319087,28833534,25128445,16703451,32358327,31193967,31317502,29081565,24640443,16742263,32435951,33554400,33553439,33522687,32538623,1048575]\ndef zc (j : Fin 30) : ℕ := zl.getD j.val 0\n\ndef Ml : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]\n\ntheorem hzG : ∀ i : Fin 25, ∀ j : Fin 30, (Ml.getD i.val 0).testBit j.val = false ↔ (zc j).testBit i.val = true := by\n  decide +kernel\n\ntheorem hfullG : ∀ i : Fin 25, (2^25 - 1 : ℕ).testBit i.val = true := by decide +kernel\n\ndef pcF (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih m => m % 2 + ih (m / 2)) n\n\ntheorem pcF_zero (m : ℕ) : pcF 0 m = 0 := rfl\ntheorem pcF_succ (n m : ℕ) : pcF (n+1) m = m % 2 + pcF n (m / 2) := rfl\n\ndef cnt (m : ℕ) : ℕ := pcF 25 m\n\ntheorem card_le_pcF : ∀ (n m : ℕ), ((Finset.range n).filter (fun i => m.testBit i = true)).card ≤ pcF n m := by\n  intro n\n  induction n with\n  | zero => intro m; simp [pcF_zero]\n  | succ n ih =>\n    intro m\n    have hsub : (Finset.range (n+1)).filter (fun i => m.testBit i = true) ⊆\n        (if m % 2 = 1 then ({0} : Finset ℕ) else ∅) ∪ ((Finset.range n).filter (fun i => (m/2).testBit i = true)).image Nat.succ := by\n      intro i hi\n      simp only [mem_filter, mem_range] at hi\n      rcases i with _ | j\n      · have h0 : m % 2 = 1 := by\n          have := hi.2; rw [Nat.testBit_zero] at this; simpa using this\n        simp [h0]\n      · have h1 : (m/2).testBit j = true := by\n          have := hi.2; rwa [Nat.testBit_succ] at this\n        apply mem_union_right\n        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), h1⟩, rfl⟩\n    have hA : (if m % 2 = 1 then ({0} : Finset ℕ) else ∅).card ≤ m % 2 := by\n      split_ifs with h <;> simp [h]\n    calc ((Finset.range (n+1)).filter (fun i => m.testBit i = true)).card\n        ≤ ((if m % 2 = 1 then ({0} : Finset ℕ) else ∅) ∪ ((Finset.range n).filter (fun i => (m/2).testBit i = true)).image Nat.succ).card := card_le_card hsub\n      _ ≤ (if m % 2 = 1 then ({0} : Finset ℕ) else ∅).card + (((Finset.range n).filter (fun i => (m/2).testBit i = true)).image Nat.succ).card := card_union_le _ _\n      _ ≤ m % 2 + pcF n (m / 2) := add_le_add hA (le_trans card_image_le (ih (m/2)))\n      _ = pcF (n+1) m := (pcF_succ n m).symm\n\ntheorem fin_card_le_cnt (m : ℕ) : (univ.filter fun i : Fin 25 => m.testBit i.val = true).card ≤ cnt m := by\n  calc (univ.filter fun i : Fin 25 => m.testBit i.val = true).card\n      = ((univ.filter fun i : Fin 25 => m.testBit i.val = true).map Fin.valEmbedding).card := (card_map _).symm\n    _ ≤ ((Finset.range 25).filter (fun i => m.testBit i = true)).card := by\n        apply card_le_card\n        intro x hx\n        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx\n        obtain ⟨i, hi, rfl⟩ := hx\n        exact mem_filter.mpr ⟨mem_range.mpr i.isLt, hi⟩\n    _ ≤ cnt m := card_le_pcF 25 m\n\ndef g : List (Fin 30) → ℕ → ℕ → Bool\n  | [], _, 0 => false\n  | [], _, _+1 => true\n  | _ :: _, _, 0 => false\n  | a :: l, m, k+1 => decide (l.length < k) || ((decide (cnt (m &&& zc a) ≤ @T@) || g l (m &&& zc a) k) && g l m (k+1))\n\ndef f (l : List (Fin 30)) (m k : ℕ) : Bool := decide (cnt m ≤ @T@) || g l m k\n\ndef Q (m : ℕ) (S : Finset (Fin 30)) (i : Fin 25) : Prop := m.testBit i.val = true ∧ ∀ j ∈ S, (zc j).testBit i.val = true\n\ninstance (m : ℕ) (S : Finset (Fin 30)) : DecidablePred (Q m S) := fun i => by unfold Q; infer_instance\n\ntheorem prune (m : ℕ) (S : Finset (Fin 30)) (h : cnt m ≤ @T@) : (univ.filter (Q m S)).card ≤ @T@ := by\n  refine le_trans (le_trans (card_le_card ?_) (fin_card_le_cnt m)) h\n  intro i hi\n  simp only [mem_filter, mem_univ, true_and, Q] at hi ⊢\n  exact hi.1\n\ntheorem g_sound : ∀ (l : List (Fin 30)) (m k : ℕ), g l m k = true → ∀ S : Finset (Fin 30),\n    S ⊆ l.toFinset → k ≤ S.card → (univ.filter (Q m S)).card ≤ @T@ := by\n  intro l\n  induction l with\n  | nil =>\n    intro m k h S hS hk\n    cases k with\n    | zero => simp [g] at h\n    | succ k =>\n      have : S = ∅ := by simpa using hS\n      subst this; simp at hk\n  | cons a l ih =>\n    intro m k h S hS hk\n    cases k with\n    | zero => simp [g] at h\n    | succ k =>\n      simp only [g, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h\n      rcases h with h | ⟨h1, h2⟩\n      · exfalso\n        have h3 := card_le_card hS\n        have h4 := List.toFinset_card_le (a :: l)\n        simp only [List.length_cons] at h4\n        omega\n      · by_cases ha : a ∈ S\n        · have hS' : S.erase a ⊆ l.toFinset := by\n            intro x hx\n            have hxa := ne_of_mem_erase hx\n            have hxS := mem_of_mem_erase hx\n            have := hS hxS\n            simp only [List.toFinset_cons, mem_insert] at this\n            rcases this with h | h\n            · exact absurd h hxa\n            · exact h\n          have hk' : k ≤ (S.erase a).card := by\n            rw [card_erase_of_mem ha]; omega\n          have heq : univ.filter (Q m S) = univ.filter (Q (m &&& zc a) (S.erase a)) := by\n            ext i\n            simp only [mem_filter, mem_univ, true_and, Q, Nat.testBit_land, Bool.and_eq_true, mem_erase]\n            constructor\n            · rintro ⟨hm, hj⟩\n              exact ⟨⟨hm, hj a ha⟩, fun j hj' => hj j hj'.2⟩\n            · rintro ⟨⟨hm, hza⟩, hj⟩\n              refine ⟨hm, fun j hjS => ?_⟩\n              by_cases hja : j = a\n              · subst hja; exact hza\n              · exact hj j ⟨hja, hjS⟩\n          rw [heq]\n          rcases h1 with h1 | h1\n          · exact prune _ _ h1\n          · exact ih (m &&& zc a) k h1 (S.erase a) hS' hk'\n        · have hS' : S ⊆ l.toFinset := by\n            intro x hx\n            have := hS hx\n            simp only [List.toFinset_cons, mem_insert] at this\n            rcases this with h | h\n            · subst h; exact absurd hx ha\n            · exact h\n          exact ih m (k+1) h2 S hS' hk\n\ntheorem f_sound (l : List (Fin 30)) (m k : ℕ) (h : f l m k = true) (S : Finset (Fin 30))\n    (hS : S ⊆ l.toFinset) (hk : k ≤ S.card) : (univ.filter (Q m S)).card ≤ @T@ := by\n  simp only [f, Bool.or_eq_true, decide_eq_true_eq] at h\n  rcases h with h | h\n  · exact prune m S h\n  · exact g_sound l m k h S hS hk\n\ntheorem check : f (List.finRange 30) (2^25 - 1) @K@ = true := @CHECK@\n\nend W5C7\n\n", "proof": "  intro M z D rows S hS\n  have hz : ∀ (i : Fin 25) (j : Fin 30), z i j ↔ (W5C7.zc j).testBit i.val = true := W5C7.hzG\n  have key := W5C7.f_sound (List.finRange 30) (2^25 - 1) @K@ W5C7.check S (by intro x _; simp) hS\n  have heq : (Finset.univ.filter fun i : Fin 25 => ∀ j ∈ S, z i j) = Finset.univ.filter (W5C7.Q (2^25 - 1) S) := by\n    ext i\n    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W5C7.Q, W5C7.hfullG i]\n    exact ⟨fun h j hj => (hz i j).1 (h j hj), fun h j hj => (hz i j).2 (h j hj)⟩\n  show (Finset.univ.filter fun i : Fin 25 => ∀ j ∈ S, z i j).card ≤ @T@\n  rw [heq]; exact key\n"}


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--pack', required=True); ap.add_argument('--cap', type=int, default=4000); ap.add_argument('--out', required=True)
    a = ap.parse_args()
    w = json.load(open(a.pack))['write']; txt = w['proof']['text'] if isinstance(w['proof'], dict) else w['proof']
    m = re.search(r'∀ S : D, (\d+) ≤ S\.card → \(rows S\)\.card ≤ (\d+) := by', txt)
    mm = re.search(r'let M : List ℕ := \[([0-9, ]+)\]', txt)
    if not m or not mm or 'let rows (S : D) := Finset.univ.filter fun i => ∀ j ∈ S, z i j' not in txt or '(M.getD i.val 0).testBit j.val = false' not in txt:
        print('SHAPE not matched'); sys.exit(4)
    K, T = int(m.group(1)), int(m.group(2)); M = [int(x) for x in mm.group(1).split(',')]
    assert len(M) == 25 and K >= 1
    zr = [sum(1 << i for i in range(25) if not M[i] >> j & 1) for j in range(30)]
    pc = lambda x: bin(x).count('1')
    memo = {}
    def size(d, mk, k):
        key = (d, mk, k)
        if key in memo: return memo[key]
        if pc(mk) <= T: r = 1
        elif k == 0:
            print('FALSE: a column set leaves', pc(mk), 'rows'); sys.exit(3)
        elif 30 - d < k: r = 1
        else: r = 1 + size(d + 1, mk & zr[d], k - 1) + size(d + 1, mk, k)
        memo[key] = r; return r
    sys.setrecursionlimit(10000)
    tot = size(0, (1 << 25) - 1, K)
    out = []; cnt = [0]
    def emit(d, mk, k):
        cnt[0] += 1; name = 'n%d' % cnt[0]
        if size(d, mk, k) <= a.cap or pc(mk) <= T or 30 - d < k:
            out.append('theorem %s : f (L %d) %d %d = true := by decide +kernel' % (name, d, mk, k)); return name
        c1 = emit(d + 1, mk & zr[d], k - 1); c2 = emit(d + 1, mk, k)
        out.append('theorem %s : f (L %d) %d %d = true := step ⟨%d, by decide⟩ %d %d %d %d rfl (by decide) %s %s' % (name, d, mk, k, d, d, mk, mk & zr[d], k - 1, c1, c2))
        return name
    root = emit(0, (1 << 25) - 1, K)
    pre = TPL['pre'].replace('@T@', str(T))
    pre = re.sub(r'def zl : List ℕ := \[[0-9,]+\]', 'def zl : List ℕ := [' + ','.join(map(str, zr)) + ']', pre)
    pre = re.sub(r'def Ml : List ℕ := \[[0-9, ]+\]', 'def Ml : List ℕ := [' + ', '.join(map(str, M)) + ']', pre)
    lib = """def L (d : ℕ) : List (Fin 30) := (List.finRange 30).drop d

theorem step (a : Fin 30) (d m m' k : ℕ) (hL : L d = a :: L (d+1)) (hm : m &&& zc a = m')
    (h1 : f (L (d+1)) m' k = true) (h2 : f (L (d+1)) m (k+1) = true) : f (L d) m (k+1) = true := by
  rw [hL]
  show (decide (cnt m ≤ @T@) || (decide ((L (d+1)).length < k) || ((decide (cnt (m &&& zc a) ≤ @T@) || g (L (d+1)) (m &&& zc a) k) && g (L (d+1)) m (k+1)))) = true
  have h1' : (decide (cnt m' ≤ @T@) || g (L (d+1)) m' k) = true := h1
  have h2' : (decide (cnt m ≤ @T@) || g (L (d+1)) m (k+1)) = true := h2
  rw [hm, h1', Bool.true_and]
  cases hc : decide (cnt m ≤ @T@)
  · rw [hc, Bool.false_or] at h2'
    rw [h2', Bool.or_true, Bool.or_true]
  · rfl

""".replace('@T@', str(T))
    i = pre.index('theorem check')
    pre = pre[:i] + lib + '\n'.join(out) + '\n\n' + pre[i:].replace('@K@', str(K)).replace('@CHECK@', root)
    body = txt.rstrip()
    assert body.endswith('sorry'); body = body[:-len('sorry')].rstrip() + '\n'
    proof = TPL['proof'].replace('@K@', str(K)).replace('@T@', str(T))
    open(a.out, 'w').write(pre + body + proof)
    print('K', K, 'T', T, 'nodes', tot, 'theorems', cnt[0], '->', a.out)


if __name__ == '__main__':
    main()
