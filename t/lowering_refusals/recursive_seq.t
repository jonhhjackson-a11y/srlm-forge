t 1
task tf(p: seq, c: int) returns (q: seq)
  requires c >= 0
  ensures len(q) == len(p)
method m(a: seq, c: int) returns (b: seq)
  requires c >= 0
  ensures len(b) == len(a)
  decreases c
{
  if c == 0 {
    b := a;
  } else {
    b := m(a, c - 1);
  }
}
{
  q := m(p, c);
}
