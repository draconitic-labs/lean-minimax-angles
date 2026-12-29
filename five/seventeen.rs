// Test the direction inequalities for seventeen points, with a
// positive control on sixteen. All finite choices are exhausted.
#![forbid(unsafe_code)]
use std::collections::BTreeSet;

type Word = u32;
const T: i32 = 9;
const L: i32 = 2 * T;
const ALL: Word = (1 << L) - 1;

fn bit(w: Word, k: i32) -> bool {
    w & (1 << k.rem_euclid(L)) != 0
}
fn ro(w: Word, k: i32) -> Word {
    (w >> k | w << (L - k)) & ALL
}
// No run of a single sign and length one may occur.
fn signs(w: Word) -> bool {
    (0..L).all(|i| bit(w, i) == bit(w, i + 1) || bit(w, i) == bit(w, i - 1))
}
fn changes(w: Word) -> usize {
    (0..T).filter(|&i| bit(w, i) != bit(w, i + 1)).count()
}
fn words(k: usize) -> Vec<Word> {
    (0..1 << T)
        .map(|w| w | ((w ^ ((1 << T) - 1)) << T))
        .filter(|&w| signs(w) && changes(w) == k)
        .collect()
}
// A ray in sector j has samples j and j+1 of its own sign.
fn slots(a: Word, b: Word) -> Word {
    let m = a & !b;
    m & ro(m, 1)
}

fn families(letters: &[Word], prefix: &mut Vec<Word>, left: usize, out: &mut Vec<Vec<Word>>) {
    if left == 0 {
        out.push(prefix.clone());
        return;
    }
    for i in 0..letters.len() {
        if letters.len() - i < left {
            break;
        }
        if prefix.iter().all(|&u| slots(u, letters[i]) != 0) {
            prefix.push(letters[i]);
            families(&letters[i + 1..], prefix, left - 1, out);
            prefix.pop();
        }
    }
}
// Rotate or reflect all words together. This normalization is applied
// to the three-change words only. All one-change extensions are tried.
fn representative(letters: &[Word]) -> Vec<Word> {
    let mut best = letters.to_vec();
    for b in [false, true] {
        for k in 0..L {
            let mut v: Vec<_> = letters
                .iter()
                .map(|&w| {
                    let x = if b { w.reverse_bits() >> (32 - L) } else { w };
                    ro(x, k)
                })
                .collect();
            v.sort_unstable();
            if v < best {
                best = v;
            }
        }
    }
    best
}
#[derive(Clone, Copy, Debug)]
struct Arc {
    lo: i32,
    hi: i32,
}
fn arcs(w: Word) -> Vec<Arc> {
    let mut a = vec![];
    for lo in 0..L {
        if bit(w, lo) && !bit(w, lo - 1) {
            let mut hi = lo + 1;
            while bit(w, hi) {
                hi += 1;
            }
            assert!(hi - lo < T);
            a.push(Arc { lo, hi });
        }
    }
    a
}
fn pair(i: usize, j: usize) -> usize {
    assert!(i < j);
    j * (j - 1) / 2 + i
}
fn triples(n: usize) -> Vec<[usize; 3]> {
    let mut v = vec![];
    for k in 2..n {
        for j in 1..k {
            for i in 0..j {
                v.push([pair(i, j), pair(j, k), pair(i, k)]);
            }
        }
    }
    v
}

// Use integer ticks for strict inequalities. One full unit is one more
// than the number of undirected pairs. Ranks of fractional parts suffice.
type Edge = (usize, usize, i32);
fn triangle(edges: &mut Vec<Edge>, w: &[Arc], e: [usize; 3], p: i32) {
    // The directed boundary uses ij, jk and ki. Only ki needs a half-turn.
    let mut a = [(0, 0, 0); 3];
    for t in 0..3 {
        let x = w[e[t]].lo;
        let y = (x + if t == 2 { T } else { 0 }) % L;
        a[t] = (y, e[t], y - x);
    }
    a.sort_unstable();
    for t in 0..3 {
        let (_, i, r) = a[t];
        let (_, j, s) = a[(t + 1) % 3];
        let h = s - r + if t == 2 { L } else { 0 };
        edges.push((i, j, (2 - h) * p + 1));
        edges.push((j, i, (h - T) * p + 1));
    }
}

// With only two arcs selected the gap must lie in (2, L-2).
fn two(edges: &mut Vec<Edge>, w: &[Arc], e: [usize; 3], p: i32) {
    let mut g = [(0, 0, 0); 2];
    let mut cnt = 0;
    for k in 0..3 {
        if w[e[k]].hi == 0 {
            continue;
        }
        let i = e[k];
        let x = w[i].lo;
        let y = (x + if k == 2 { T } else { 0 }) % L;
        g[cnt] = (y, i, y - x);
        cnt += 1;
    }
    if cnt != 2 {
        return;
    }
    let (a, i, r) = g[0];
    let (b, j, s) = g[1];
    let h = s - r + if a > b { L } else { 0 };
    edges.push((i, j, (2 - h) * p + 1));
    edges.push((j, i, (h + 2 - L) * p + 1));
}
fn feasible(n: usize, assigned: &[Arc], abc: &[[usize; 3]]) -> bool {
    let p = n as i32 + 1;
    let mut edges = Vec::with_capacity(6 * abc.len());
    let mut x = Vec::with_capacity(n);
    let mut ub = Vec::with_capacity(n);
    for a in assigned {
        x.push(a.lo * p + 1);
        ub.push(a.hi * p);
    }
    for &e in abc {
        if e.iter().all(|&i| assigned[i].hi > 0) {
            triangle(&mut edges, assigned, e, p);
        } else {
            two(&mut edges, assigned, e, p);
        }
    }
    // Longest paths. A strict upper endpoint may not be reached.
    for _ in 0..n {
        let mut changed = false;
        for &(i, j, d) in &edges {
            let b = x[i] + d;
            if x[j] < b {
                if b >= ub[j] {
                    return false;
                }
                x[j] = b;
                changed = true;
            }
        }
        if !changed {
            return true;
        }
    }
    false
}

#[derive(Default)]
struct Stats {
    nodes: u64,
}
fn search(
    assigned: &mut [Arc],
    domain: &[Vec<Arc>],
    abc: &[[usize; 3]],
    q: &[usize],
    s: &mut Stats,
) -> bool {
    s.nodes += 1;
    if !feasible(assigned.len(), assigned, abc) {
        return false;
    }
    if q.is_empty() {
        return true;
    }
    let i = q[0];
    for &arc in &domain[i] {
        assigned[i] = arc;
        if search(assigned, domain, abc, &q[1..], s) {
            return true;
        }
    }
    assigned[i] = Arc { lo: 0, hi: 0 };
    false
}
// Reject a cell if no choice of the other two cells can fulfill
// even the weak integer bounds on the three circular gaps.
fn reduce(d: &mut [Word], abc: &[[usize; 3]]) -> bool {
    loop {
        let mut changed = false;
        for &[i, j, k] in abc {
            let (mut a, mut b, mut c) = (0, 0, 0);
            let mut f = d[i];
            while f != 0 {
                let x = f.trailing_zeros() as i32;
                f &= f - 1;
                let mut g = d[j];
                while g != 0 {
                    let y = g.trailing_zeros() as i32;
                    g &= g - 1;
                    let mut h = d[k];
                    while h != 0 {
                        let z = h.trailing_zeros() as i32;
                        h &= h - 1;
                        let mut v = [x, y, (z + T) % L];
                        v.sort_unstable();
                        let gaps = [v[1] - v[0], v[2] - v[1], L + v[0] - v[2]];
                        if gaps.iter().all(|&r| 2 <= r && r <= T) {
                            a |= 1 << x;
                            b |= 1 << y;
                            c |= 1 << z;
                        }
                    }
                }
            }
            if a == 0 {
                return false;
            }
            if a != d[i] || b != d[j] || c != d[k] {
                d[i] = a;
                d[j] = b;
                d[k] = c;
                changed = true;
            }
        }
        if !changed {
            return true;
        }
    }
}
// Test one word family. For each undirected pair choose one connected
// component of its surviving sectors. The geometry imposes a system
// of difference constraints inside these intervals.
fn valid(v: &[Word], s: &mut Stats, abc: &[[usize; 3]]) -> bool {
    let mut domain = vec![];
    let mut chosen = vec![];
    let mut q = vec![];
    let mut set = vec![];
    for j in 1..v.len() {
        for i in 0..j {
            set.push(slots(v[i], v[j]));
        }
    }
    if !reduce(&mut set, abc) {
        return false;
    }
    for d in set {
        let choices = arcs(d);
        if choices.is_empty() {
            return false;
        }
        if choices.len() == 1 {
            chosen.push(choices[0]);
        } else {
            q.push(domain.len());
            chosen.push(Arc { lo: 0, hi: 0 });
        }
        domain.push(choices);
    }
    q.sort_by_key(|&i| {
        (
            domain[i].len(),
            domain[i].iter().map(|a| a.hi - a.lo).sum::<i32>(),
        )
    });
    search(&mut chosen, &domain, abc, &q, s)
}
fn exclude(inside: usize) {
    let required: usize = 17;
    let mut v = vec![];
    let mut h = vec![];
    families(&words(3), &mut vec![], inside, &mut v);
    families(&words(1), &mut vec![], required - inside, &mut h);
    let orbits: BTreeSet<_> = v.iter().map(|x| representative(x)).collect();
    println!(
        "Three changes: {inside}, families {}, orbits {}, one-change extensions per orbit {}",
        v.len(),
        orbits.len(),
        h.len()
    );
    // Any larger family would contain a family of thirteen.
    if inside == 13 {
        assert!(v.is_empty());
        return;
    }
    let mut s = Stats::default();
    let f = triples(inside);
    let g = triples(required);
    let mut good = 0;
    for w in orbits {
        if !valid(&w, &mut s, &f) {
            continue;
        }
        good += 1;
        for a in &h {
            let mut z = w.clone();
            z.extend(a);
            assert!(!valid(&z, &mut s, &g), "Unresolved family: {z:?}");
        }
    }
    println!(
        "Surviving orbits {good}, full families excluded {}, interval nodes {}",
        good * h.len(),
        s.nodes
    );
}

fn main() {
    // Four binary choices along successive axes at angles j*pi/4, with
    // distances 128^(-j). Rotate by 0.31 units before sampling the signs.
    let control = [
        511, 229439, 25039, 253967, 6643, 235571, 31171, 260099, 2044, 230972, 26572, 255500, 8176,
        237104, 32704, 261632,
    ];
    assert!(valid(&control, &mut Stats::default(), &triples(16)));
    println!("Sixteen-point control accepted");
    for k in (9..=13).rev() {
        exclude(k);
    }
    println!("Seventeen points excluded");
}
