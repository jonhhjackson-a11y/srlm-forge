t 1
task tf(p: seq<seq>) returns (q: seq<seq>)
  ensures q == p
spec fun sf(a: seq<seq>): seq<seq> = a[0..0]
{
  q := p;
}
