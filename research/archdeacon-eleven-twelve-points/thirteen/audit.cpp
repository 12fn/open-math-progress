// Independent scorer: restrict each row to three symbols and compare cycles literally.
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
namespace fs=std::filesystem;
using Rows=vector<string>;
constexpr string_view labels="0123456789ABC";
constexpr int buckets=512;

void require(bool test,const string& message){
    if(!test)throw runtime_error(message);
}

struct Score{
    int total=0;
    vector<int> deletion;
};

Score recount(const Rows& rows){
    int n=rows.size();
    unsigned expected=(1U<<n)-1;
    for(int v=0;v<n;v++){
        require(rows[v].size()==size_t(n-1),"invalid row length");
        unsigned seen=1U<<v;
        for(char c:rows[v]){
            auto i=labels.find(c);
            require(i<size_t(n) && !(seen&(1U<<i)),"invalid row alphabet");
            seen|=1U<<i;
        }
        require(seen==expected,"incomplete row");
    }
    Score score{0,vector<int>(n)};
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)
    for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
        array<int,4> vertices{a,b,c,d};
        bool forward=true,reverse=true;
        for(int i=0;i<4 && (forward || reverse);i++){
            array<char,3> triple{};
            int used=0;
            for(char s:rows[vertices[i]])
                if(s==labels[a] || s==labels[b] || s==labels[c] || s==labels[d])triple[used++]=s;
            rotate(triple.begin(),min_element(triple.begin(),triple.end()),triple.end());
            auto wanted=triple;
            sort(wanted.begin(),wanted.end());
            if(i%2)swap(wanted[1],wanted[2]);
            forward=forward && triple==wanted;
            swap(wanted[1],wanted[2]);
            reverse=reverse && triple==wanted;
        }
        if(forward || reverse)continue;
        score.total++;
        for(int v:vertices)score.deletion[v]++;
    }
    for(int& value:score.deletion)value=score.total-value;
    return score;
}

Rows drop(const Rows& rows,int removed){
    Rows result;
    char symbol=labels[removed];
    for(size_t i=0;i<rows.size();i++){
        if(i==size_t(removed))continue;
        string row;
        for(char c:rows[i])if(c!=symbol){
            auto old=labels.find(c);
            row+=labels[old-(old>size_t(removed))];
        }
        result.push_back(move(row));
    }
    return result;
}

string flatten(const Rows& rows){
    string result;
    for(const auto& row:rows){
        if(!result.empty())result+=' ';
        result+=row;
    }
    return result;
}

string normalized(const Rows& rows){
    int n=rows.size();
    string best(n*n-1,'Z');
    vector<int> roots(n);
    iota(roots.begin(),roots.end(),0);
    for(int root:roots)for(int backward:{0,1}){
        string neighbors=rows[root];
        if(backward)reverse(neighbors.begin(),neighbors.end());
        for(int offset=0;offset<n-1;offset++){
            array<char,128> names{};
            array<int,13> inverse{};
            inverse[0]=root;
            names[labels[root]]='0';
            for(int i=1;i<n;i++){
                char old=neighbors[(offset+i-1)%(n-1)];
                inverse[i]=labels.find(old);
                names[old]=labels[i];
            }
            bool beats=false;
            string value(labels.substr(1,n-1));
            for(int i=1;i<n;i++){
                string row=rows[inverse[i]];
                for(char& old:row)old=names[old];
                if(backward)reverse(row.begin(),row.end());
                rotate(row.begin(),find(row.begin(),row.end(),'0'),row.end());
                value+=' ';
                value+=row;
                if(!beats){
                    int comparison=value.compare(best.substr(0,value.size()));
                    if(comparison>0)break;
                    beats=comparison<0;
                }
            }
            if(value.size()==best.size() && value<best)best=move(value);
        }
    }
    return best;
}

struct Table{
    fs::path directory;
    int order,width;
    vector<uint64_t> starts{0};
    Table(fs::path directory,int order):directory(move(directory)),order(order),
        width(1+((order-1)*(order-2)+1)/2){
        for(int i=0;i<buckets;i++){
            auto bytes=fs::file_size(path(i));
            require(bytes%width==0,"misaligned table");
            starts.push_back(starts.back()+bytes/width);
        }
    }
    fs::path path(int bin)const{return directory/(to_string(bin)+".bin");}

    pair<int,Rows> decode(const string& record)const{
        Rows rows{string(labels.substr(1,order-1))};
        int index=0;
        for(int i=1;i<order;i++){
            string row="0";
            for(int j=1;j<order-1;j++,index++){
                unsigned char value=record[1+index/2];
                row+=labels.at(index%2?value>>4:value&15);
            }
            rows.push_back(move(row));
        }
        return {static_cast<unsigned char>(record[0]),move(rows)};
    }

    vector<pair<int,Rows>> sample(size_t size,uint64_t seed)const{
        require(size<=starts.back(),"sample exceeds population");
        mt19937_64 rng(seed);
        uniform_int_distribution<uint64_t> index(0,starts.back()-1);
        set<uint64_t> picked;
        while(picked.size()<size)picked.insert(index(rng));
        vector<pair<int,Rows>> result;
        int current=-1;
        ifstream input;
        for(auto entry:picked){
            int bin=upper_bound(starts.begin(),starts.end(),entry)-starts.begin()-1;
            if(bin!=current){
                input.close();
                input.open(path(bin),ios::binary);
                current=bin;
            }
            input.seekg((entry-starts[bin])*width);
            string record(width,'\0');
            require(bool(input.read(record.data(),width)),"failed to read random record");
            result.push_back(decode(record));
        }
        return result;
    }
};

void audit(const Table& table,const string& path,size_t sample,uint64_t seed){
    auto examples=table.sample(sample,seed);
    require(table.order==12,"audit expects order 12");
    ifstream file(path,ios::binary);
    uint64_t length=fs::file_size(path);
    constexpr int width=121;
    require(length%width==0,"invalid reference format");
    string reference(length,'\0');
    require(bool(file.read(reference.data(),length)),"failed to read order-11 input");
    uint64_t qualifying=0;
    array<uint64_t,256> histogram{};
    for(const auto& [stored,rows]:examples){
        auto scored=recount(rows);
        require(stored==scored.total && stored<=154,"score mismatch");
        histogram[stored]++;
        for(int v=0;v<12;v++)if(scored.deletion[v]<=102){
            qualifying++;
            string target=normalized(drop(rows,v));
            size_t left=0,right=length/width;
            while(left<right){
                size_t mid=(left+right)/2;
                if(reference.compare(mid*width,width-1,target)<0)left=mid+1;
                else right=mid;
            }
            require(left<length/width && !reference.compare(left*width,width-1,target),
                    "qualifying deletion missing: "+target);
        }
    }
    cout<<"audited "<<examples.size()<<" classes and "<<qualifying<<" qualifying deletions";
    for(int i=0;i<256;i++)if(histogram[i])cout<<' '<<i<<'='<<histogram[i];
    cout<<'\n';
}

Rows folded(int n){
    Rows rows;
    for(int v=0;v<n;v++){
        string front,back;
        for(int j=1;j<n;j++){
            int other=(v+j)%n;
            ((v+other)%n<n/2?front:back)+=labels[other];
        }
        reverse(back.begin(),back.end());
        rows.push_back(front+back);
    }
    return rows;
}

void generate_plants(const Table& table,const string& out,uint64_t seed){
    mt19937_64 rng(seed);
    vector<pair<int,Rows>> examples=table.sample(6,seed);
    vector<Rows> plants{folded(13)};
    auto even=plants.front();
    swap(even[0][0],even[0][1]);
    plants.push_back(even);
    for(auto [source,rows]:examples){
        require(recount(rows).total==source,"incorrect plant source score");
        string tip(labels.substr(0,12));
        shuffle(tip.begin(),tip.end(),rng);
        for(auto& row:rows)row.insert(uniform_int_distribution<int>(0,10)(rng)+1,1,'C');
        rows.push_back(tip);
        plants.push_back(move(rows));
    }
    ofstream file(out);
    for(const auto& x:plants){
        auto s=recount(x);
        file<<s.total<<' '<<normalized(x)<<'\n';
        cout<<"plant "<<s.total<<" deletions";
        for(int d:s.deletion)cout<<' '<<d;
        cout<<'\n';
    }
    require(recount(plants[0]).total==225 && recount(plants[1]).total==232,"unexpected reference scores");
    require(bool(file),"failed to write plants");
}

int main(int argc,char** argv){
    try{
        require(argc>=3,"usage: audit sample TABLE REFERENCE COUNT SEED | plants TABLE OUTPUT SEED | hits FILE | parity");
        string mode=argv[1];
        if(mode=="sample" && argc==6)audit(Table(argv[2],12),argv[3],stoull(argv[4]),stoull(argv[5]));
        else if(mode=="plants" && argc==5)generate_plants(Table(argv[2],12),argv[3],stoull(argv[4]));
        else if(mode=="hits" && argc==3){
            ifstream file(argv[2]);
            require(bool(file),"failed to open hits");
            int expected;
            uint64_t count=0;
            while(file>>expected){
                Rows rows(13);
                for(auto& row:rows)require(bool(file>>row),"truncated hit");
                require(recount(rows).total==expected,"incorrect hit score");
                count++;
            }
            require(file.eof(),"invalid hit data");
            cout<<"independently rechecked "<<count<<" order-13 systems\n";
        }else if(mode=="parity" && argc==3){
            Rows rows=folded(13);
            swap(rows[0][0],rows[0][1]);
            cout<<recount(rows).total<<' '<<flatten(rows)<<'\n';
            ifstream file(argv[2]);
            string line;
            while(getline(file,line)){
                Rows lower;
                for(int i=0;i<9;i++)lower.push_back(line.substr(i*9,8));
                auto score=recount(lower);
                if(score.total==39 && count_if(score.deletion.begin(),score.deletion.end(),[](int d){return d<=21;})<2){
                    cout<<"score 39 with fewer than two deletions through 21: "<<line<<" deletions";
                    for(int d:score.deletion)cout<<' '<<d;
                    cout<<'\n';
                    break;
                }
            }
        }else throw runtime_error("invalid audit arguments");
    }catch(const exception& e){
        cerr<<"AUDIT ERROR: "<<e.what()<<'\n';
        return 1;
    }
}
